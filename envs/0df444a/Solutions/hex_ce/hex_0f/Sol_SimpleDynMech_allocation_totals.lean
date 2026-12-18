-- Prove2me | solution 1 for SimpleDynMech.allocation_totals
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:17:44.701481+00:00
-- url     : https://prove2.me/submissions/3ccce6f8-4a6a-4b4f-a16b-5ea34c750fe7

import Definitions.hex_30.hex_ef.Def_SimpleDynMech_Revenue
import Theorems.hex_9e.hex_5f.Thm_SimpleDynMech_lemma_2
import Definitions.hex_4c.hex_f6.Def_SimpleDynMech_AllocationTotals
import Definitions.hex_10.hex_5a.Def_SimpleDynMech_Mechanism
import Definitions.hex_f7.hex_66.Def_SimpleDynMech_Subdifferential

open SimpleDynMech MeasureTheory Set Filter
private abbrev D := Icc (0 : ℝ) 1

private theorem truth {m : Market} (M : Mechanism m) (hi : IsIC M)
    {t : ℕ} (ht : t < m.T) {v : ℝ} (hv : v ∈ D) :
    utility M t v = bidPayoff M t v v (utility M (t+1) v) := by
  unfold utility
  conv_lhs => rw [show m.T - t = (m.T - (t+1))+1 by omega, utilityAux]
  rw [show m.T - (m.T - (t+1) + 1) = t by omega]
  apply IsGreatest.csSup_eq
  exact ⟨⟨v,hv,rfl⟩, fun _ ⟨b,hb,e⟩ => e ▸ hi t ht v hv b hb⟩

private theorem bid_le {m : Market} (M : Mechanism m) (hi : IsIC M)
    {t : ℕ} (ht : t < m.T) {v b : ℝ} (hv : v ∈ D) (hb : b ∈ D) :
    bidPayoff M t v b (utility M (t+1) v) ≤ utility M t v := by
  rw [truth M hi ht hv]
  exact hi t ht v hv b hb

private theorem densInt {m : Market} (M : Mechanism m) (ha : IsAEMeasurableMech M)
    {t : ℕ} (ht : t < m.T) : Integrable (presentDensity M t) (m.μ.restrict D) := by
  induction t with
  | zero => exact m.f_integrable 0 ht
  | succ t ih =>
    have ht' : t < m.T := by omega
    apply (m.f_integrable _ ht).add
    apply (ih ht').mul_bdd (c := 1) (aemeasurable_const.sub (ha t ht').1).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with x hx
    have h := M.r_mem t ht' x hx
    change ‖1 - M.r t x‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.2)]
    linarith [h.1]

private theorem total {m : Market} (M : Mechanism m) (ha : IsAEMeasurableMech M)
    (g V : ℕ → ℝ → ℝ)
    (hg : ∀ t < m.T, AEMeasurable (g t) (m.μ.restrict D) ∧ MapsTo (g t) D D)
    (hV : ∀ t < m.T, ∀ v ∈ D, V t v = g t v + (1 - M.r t v) * V (t+1) v)
    (hend : ∀ v ∈ D, V m.T v = 0) :
    (∑ t ∈ Finset.range m.T, ∫ v in D, g t v * presentDensity M t v ∂m.μ) =
      ∫ v in D, ∑ t ∈ Finset.range m.T, V t v * m.f t v ∂m.μ := by
  rw [← integral_finsetSum]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    have H (n : ℕ) (hn : n ≤ m.T) :
        (∑ t ∈ Finset.range n, g t v * presentDensity M t v) +
          V n v * (presentDensity M n v - m.f n v) =
        ∑ t ∈ Finset.range n, V t v * m.f t v := by
      induction n with
      | zero => simp [presentDensity]
      | succ n ih =>
        rw [Finset.sum_range_succ,Finset.sum_range_succ]
        have h := ih (by omega)
        rw [hV n (by omega) v hv] at h ⊢
        rw [presentDensity]
        linarith only [h]
    simpa [hend v hv] using H m.T le_rfl
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    apply (densInt M ha ht').bdd_mul (c := 1) (hg t ht').1.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv
    have h := (hg t ht').2 hv
    simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2


private theorem expandWeight (m : Market) (r : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (t : ℕ) (u : ℝ) :
    serviceWeight m d r t u =
      ∑ j ∈ Finset.Ico t m.T, d j * r j u * ∏ i ∈ Finset.Ico t j, (1-r i u) := by
  rw [serviceWeight]
  split
  next ht =>
    rw [expandWeight m r d (t+1) u,Finset.sum_eq_sum_Ico_succ_bot ht,Finset.mul_sum]
    simp only [Finset.Ico_self,Finset.prod_empty,mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.prod_eq_prod_Ico_succ_bot (show t < j from (Finset.mem_Ico.mp hj).1)]
    ring
  next ht => simp [Finset.Ico_eq_empty_of_le (by omega : m.T ≤ t)]
termination_by m.T-t

private theorem wMeas {m : Market} (M : Mechanism m) (ha : IsAEMeasurableMech M) (d : ℕ → ℝ) (t : ℕ) :
    AEMeasurable (serviceWeight m d M.r t) (m.μ.restrict D) := by
  by_cases ht : t < m.T
  · have e : serviceWeight m d M.r t = fun v => d t * M.r t v + (1-M.r t v) * serviceWeight m d M.r (t+1) v :=
      funext fun v => by rw [serviceWeight,dif_pos ht]
    rw [e]
    exact (aemeasurable_const.mul (ha t ht).1).add ((aemeasurable_const.sub (ha t ht).1).mul (wMeas M ha d (t+1)))
  · have e : serviceWeight m d M.r t = fun _ => 0 := funext fun v => by rw [serviceWeight,dif_neg ht]
    rw [e]; exact aemeasurable_const
termination_by m.T-t

private theorem wbound {m : Market} (M : Mechanism m) (d : ℕ → ℝ) (hd : ∀ t < m.T, d t ∈ D)
    (t : ℕ) {v : ℝ} (hv : v ∈ D) : serviceWeight m d M.r t v ∈ D := by
  rw [serviceWeight]
  split
  next ht =>
    have h := wbound M d hd (t+1) hv
    have r := M.r_mem t ht v hv
    have hh := sub_nonneg.mpr r.2
    exact ⟨add_nonneg (mul_nonneg (hd _ ht).1 r.1) (mul_nonneg hh h.1),
      by nlinarith only [mul_le_mul_of_nonneg_right (hd _ ht).2 r.1,mul_le_mul_of_nonneg_left h.2 hh]⟩
  next => simp [D]
termination_by m.T-t

private theorem weightedInt {m : Market} (M : Mechanism m) (ha : IsAEMeasurableMech M) (hi : IsIC M)
    (t : ℕ) (V : ℕ → ℝ → ℝ)
    (hg : ℕ → ℝ → ℝ) (hga : ∀ s < m.T, AEMeasurable (hg s) (m.μ.restrict D))
    (hgb : ∀ s < m.T, MapsTo (hg s) D D)
    (hV : ∀ s < m.T, ∀ v ∈ D, V s v = hg s v + (1-M.r s v) * V (s+1) v)
    (hend : ∀ s, m.T ≤ s → ∀ v ∈ D, V s v = 0) :
    ∃ g, (∀ v ∈ D, g v = V t v) ∧ AEMeasurable g (m.μ.restrict D) ∧
      ∀ v ∈ D, ‖g v‖ ≤ ((m.T-t:ℕ):ℝ) := by
  by_cases ht : t < m.T
  · obtain ⟨f,hef,haf,hbf⟩ := weightedInt M ha hi (t+1) V hg hga hgb hV hend
    refine ⟨fun v => hg t v + (1-M.r t v)*f v, fun v hv => by dsimp only; rw [hef v hv,hV t ht v hv],?_,?_⟩
    · exact (hga _ ht).add ((aemeasurable_const.sub (ha _ ht).1).mul haf)
    · intro v hv
      have hr := M.r_mem t ht v hv
      have hb := hgb t ht hv
      have hf := hbf v hv
      have h₁ := abs_add_le (hg t v) ((1-M.r t v)*f v)
      rw [abs_mul,abs_of_nonneg hb.1,abs_of_nonneg (sub_nonneg.mpr hr.2)] at h₁
      rw [show m.T-t = (m.T-(t+1))+1 by omega,Nat.cast_add,Nat.cast_one]
      simp only [Real.norm_eq_abs] at *
      nlinarith only [h₁,hb.2,hf,mul_nonneg hr.1 (abs_nonneg (f v))]
  · exact ⟨fun _ => 0,fun v hv => (hend t (by omega) v hv).symm,aemeasurable_const,fun _ _ => by simp⟩
termination_by m.T-t

private theorem payrec {m : Market} (M : Mechanism m) (hi : IsIC M) {t : ℕ} (ht : t < m.T) {v : ℝ} (hv : v ∈ D) :
    v * serviceWeight m m.δ M.r t v - utility M t v =
      M.p t v + (1 - M.r t v) * (v * serviceWeight m m.δ M.r (t+1) v - utility M (t+1) v) := by
  rw [serviceWeight,dif_pos ht,truth M hi ht hv]
  unfold bidPayoff
  ring

theorem solution (m : Market) (M : Mechanism m) (ha : IsAEMeasurableMech M) (hi : IsIC M) (hp : IsVP M) :
    (∀ t < m.T, ∀ v ∈ Icc (0:ℝ) 1, utility M t v = allocationUtility m M.r t v) ∧
    revenue M = allocationRevenue m M.r ∧ sold M = allocationSold m M.r ∧ sold M ≤ m.T := by
  have hu t (ht : t < m.T) v (hv : v ∈ D) := lemma_2 m M hi hp t ht v hv
  simp only [← expandWeight] at hu
  refine ⟨hu,?_,?_,?_⟩
  · let V := fun t v => v * serviceWeight m m.δ M.r t v - utility M t v
    have hrec t (ht : t < m.T) v (hv : v ∈ D) : V t v = _ := payrec M hi ht hv
    have hend t (ht : m.T ≤ t) v (_ : v ∈ D) : V t v = 0 := by
      simp [V,serviceWeight.eq_def m _ _ t v,ht.not_gt,utility,Nat.sub_eq_zero_of_le ht,utilityAux]
    rw [revenue,total M ha M.p V (fun t ht => ⟨(ha t ht).2,M.p_mem t ht⟩) hrec (hend _ le_rfl)]
    unfold allocationRevenue
    rw [← integral_finsetSum]
    · apply setIntegral_congr_fun measurableSet_Icc
      intro v hv
      apply Finset.sum_congr rfl
      intro t ht
      simp [V,allocationUtility,hu t (Finset.mem_range.mp ht) v hv]
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      obtain ⟨g,he,hg,hb⟩ := weightedInt M ha hi t V M.p (fun s hs => (ha s hs).2) (fun s hs => M.p_mem s hs) hrec hend
      refine ((m.f_integrable t ht').bdd_mul hg.aestronglyMeasurable (c := ((m.T-t:ℕ):ℝ)) ?_).congr ?_
      · filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv using hb v hv
      · filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv
        rw [he v hv]; simp [V,allocationUtility,hu t ht' v hv]
  all_goals
    let S := serviceWeight m (fun _ => 1) M.r
    have hS t := wMeas M ha (fun _ => 1) t
    have hb t v (hv : v ∈ D) : S t v ∈ D := wbound M _ (by simp [D]) _ hv
    have hint t (ht : t < m.T) : Integrable (fun v => S t v * m.f t v) (m.μ.restrict D) := by
      apply (m.f_integrable t ht).bdd_mul (hS t).aestronglyMeasurable (c := 1)
      filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv
      change ‖S t v‖ ≤ 1
      simpa [Real.norm_eq_abs,abs_of_nonneg (hb t v hv).1] using (hb t v hv).2
    have he := total M ha M.r S (fun t ht => ⟨(ha t ht).1,M.r_mem t ht⟩)
      (fun t ht v _ => by simp [S,serviceWeight.eq_def m _ _ t v,ht])
      (fun v _ => by simp [S,serviceWeight.eq_def m _ _ m.T v])
    change sold M = _ at he
    rw [integral_finsetSum _ (fun t ht => hint t (Finset.mem_range.mp ht))] at he
    first | exact he | rw [he]
  calc
    _ ≤ ∑ _t ∈ Finset.range m.T, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [← m.f_mass t ht']
      apply integral_mono_ae (hint t ht') (m.f_integrable t ht')
      filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv
      exact mul_le_of_le_one_left (m.f_nonneg t ht' v hv) (hb t v hv).2
    _ = _ := by simp
