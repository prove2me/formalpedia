-- Prove2me | solution 1 for TemporalVoter.lemma_2_8
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T09:58:55.543405+00:00
-- url     : https://prove2.me/submissions/e5befe74-dae2-47e7-a8c9-775b4e471605

import Mathlib.Tactic.Linarith
import Definitions.hex_bd.hex_dd.Def_TemporalVoter_minoritySet
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory TemporalVoter Finset Preorder
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 1600000

private theorem voterLaw_probability {V : Type} [Fintype V] (T : TemporalGraph V) (k : ℕ)
    (state : V → Fin k) : IsProbabilityMeasure (voterLaw T k state) := by
  unfold voterLaw
  infer_instance

private theorem voterLaw_condExp_pair {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (state : V → Fin k) (t : ℕ) (f : (V → Fin k) → (V → Fin k) → ℝ) :
    (voterLaw T k state)[fun ω => f (ω t) (ω (t + 1)) |
      Filtration.piLE (X := fun _ : ℕ => V → Fin k) t]
      =ᵐ[voterLaw T k state] fun ω => ∫ y, f (ω t) y ∂stepLaw T t (ω t) := by
  have := voterLaw_probability T k state
  let eval (ω : ℕ → V → Fin k) := (ω t, ω (t + 1))
  have heval : Measurable eval := (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  have hi : Integrable f.uncurry ((voterLaw T k state).map eval) := Integrable.of_finite
  have hce := @Kernel.condExp_traj (fun _ => V → Fin k) (fun _ => inferInstance)
    (stepKernel T k) (fun _ => inferInstance) ℝ inferInstance inferInstance inferInstance
    0 t (Nat.zero_le t) (fun _ => state) (f.uncurry ∘ eval) (hi.comp_measurable heval)
  change (voterLaw T k state)[fun ω => f (ω t) (ω (t + 1)) |
    Filtration.piLE (X := fun _ : ℕ => V → Fin k) t] =ᵐ[voterLaw T k state] _ at hce
  refine hce.trans (ae_of_all _ fun ω => ?_)
  let ρ := Kernel.traj (stepKernel T k) t (frestrictLe t ω)
  have hprefixMap : ρ.map (frestrictLe t) = Measure.dirac (frestrictLe t ω) := by
    change (Kernel.traj (stepKernel T k) t (frestrictLe t ω)).map (frestrictLe t) = _
    rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
  have hprefix : ∀ᵐ y ∂ρ, frestrictLe t y = frestrictLe t ω := by
    apply (ae_map_iff (measurable_frestrictLe t).aemeasurable (MeasurableSet.singleton _)).1
    rw [hprefixMap, ae_dirac_eq]
    rfl
  have hcurr : ∀ᵐ y ∂ρ, y t = ω t := hprefix.mono fun y hy =>
    congrFun hy (⟨t, Finset.mem_Iic.2 le_rfl⟩ : ↥(Finset.Iic t))
  have hnext : Measurable (fun ω : ℕ → V → Fin k => ω (t + 1)) := measurable_pi_apply _
  have hmap : ρ.map (fun ω => ω (t + 1)) = stepLaw T t (ω t) := by
    change (Kernel.traj (stepKernel T k) t (frestrictLe t ω)).map (fun ω => ω (t + 1)) = _
    rw [← Kernel.map_apply _ hnext _, Kernel.map_traj_succ_self]
    rfl
  have hm : Measurable (f (ω t)) := measurable_of_finite _
  have hmapIntegral := integral_map (μ := ρ) hnext.aemeasurable hm.aestronglyMeasurable
  rw [hmap] at hmapIntegral
  exact (integral_congr_ae (hcurr.mono fun y hy => by
    change f (y t) (y (t + 1)) = f (ω t) (y (t + 1))
    rw [hy])).trans hmapIntegral.symm

private def zeroVote (q : Fin 2) : ℝ := if q = 0 then 1 else 0

private theorem vertexLaw_zero_vote {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ)
    (state : V → Fin 2) (v : V) :
    (∫ q, zeroVote q ∂(vertexLaw T t state v).toMeasure) =
      (zeroVote (state v) + (∑ w ∈ (T.G t).neighborFinset v, zeroVote (state w)) / T.d v) / 2 := by
  let : MeasurableSpace V := ⊤
  have : DiscreteMeasurableSpace V := ⟨fun _ => trivial⟩
  have hstate : Measurable state := measurable_of_finite _
  let N := (T.G t).neighborFinset v
  have hd : 0 < T.d v := T.one_le_d v
  have hNcard : N.card = T.d v := by simp [N, T.degree_eq]
  have hN : N.Nonempty := card_pos.mp (hNcard.symm ▸ hd)
  have hs : MeasurableSet ({(0 : Fin 2)} : Set (Fin 2)) := MeasurableSet.singleton _
  have hind : zeroVote = ({(0 : Fin 2)} : Set (Fin 2)).indicator (fun _ => (1 : ℝ)) := by
    funext q
    simp [zeroVote, Set.indicator]
  have hi : (∫ q, zeroVote q ∂(vertexLaw T t state v).toMeasure) =
      ((vertexLaw T t state v).toMeasure {0}).toReal := by
    rw [hind, integral_indicator_const 1 hs, measureReal_def, smul_eq_mul, mul_one]
  rw [hi]
  let p (copy : Bool) : PMF (Fin 2) :=
    if copy then (if h : N.Nonempty then (PMF.uniformOfFinset N h).map state else PMF.pure (state v))
    else PMF.pure (state v)
  change (((PMF.uniformOfFintype Bool).bind p).toMeasure {0}).toReal = _
  have hu : (univ : Finset Bool) = {false, true} := by decide
  rw [PMF.toMeasure_bind_apply _ _ _ hs, tsum_fintype, hu, Finset.sum_pair Bool.false_ne_true]
  simp only [p, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, Bool.false_eq_true,
    if_false, if_true, dif_pos hN]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [PMF.toMeasure_pure_apply _ _ hs,
    PMF.toMeasure_map_apply _ _ _ hstate hs,
    PMF.toMeasure_uniformOfFinset_apply hN _ (hstate hs), ENNReal.toReal_div, hNcard]
  simp only [ENNReal.toReal_natCast]
  have hcard : ((N.filter fun w => w ∈ state ⁻¹' ({0} : Set (Fin 2))).card : ℝ) =
      ∑ w ∈ N, zeroVote (state w) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : state w = 0 <;> simp [hw, zeroVote]
  rw [hcard]
  by_cases hv : state v = 0 <;> simp [zeroVote, hv] <;> ring

private def edgeSum {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ) (f : V → V → ℝ) : ℝ :=
  ∑ v, ∑ w ∈ (T.G t).neighborFinset v, f v w

private theorem edgeSum_swap {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ) (f : V → V → ℝ) :
    edgeSum T t (fun v w => f w v) = edgeSum T t f := by
  simp only [edgeSum, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => by rw [SimpleGraph.adj_comm]

private theorem edgeSum_add {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ) (f g : V → V → ℝ) :
    edgeSum T t (fun v w => f v w + g v w) = edgeSum T t f + edgeSum T t g := by
  simp only [edgeSum, Finset.sum_add_distrib]

private theorem edgeSum_mono {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ) (f g : V → V → ℝ)
    (h : ∀ v w, f v w ≤ g v w) : edgeSum T t f ≤ edgeSum T t g :=
  Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => h v w

private theorem edgeSum_weight {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ) (f : V → ℝ) :
    edgeSum T t (fun v _ => f v) = ∑ v, (T.d v : ℝ) * f v := by
  simp [edgeSum, nsmul_eq_mul, T.degree_eq]

private def oneWay {V : Type} (S : Finset V) (v w : V) : ℝ :=
  if v ∈ S ∧ w ∉ S then 1 else 0

private theorem cut_as_oneWay {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ) (S : Finset V) :
    T.cut t S = edgeSum T t (oneWay S) := by
  unfold TemporalGraph.cut SpectralSparsify.Decomp.cutEdges
  rw [Finset.card_filter, Nat.cast_sum]
  push_cast
  rw [Finset.sum_product' S Sᶜ (fun v w => (if (T.G t).Adj v w then 1 else 0 : ℝ))]
  have hs : Sᶜ = Finset.univ.filter (fun w => w ∉ S) := by ext w; simp
  rw [hs]
  simp only [edgeSum, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter, oneWay]
  trans ∑ v : V, if v ∈ S then
    ∑ w : V, if w ∉ S then (if (T.G t).Adj v w then (1 : ℝ) else 0) else 0 else 0
  · rw [← Finset.sum_filter]
    simp
  · refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · simp only [hv, if_true, true_and]
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> rfl
    · simp [hv]

private theorem cut_compl {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ) (S : Finset V) :
    T.cut t Sᶜ = T.cut t S := by
  rw [cut_as_oneWay, cut_as_oneWay, ← edgeSum_swap T t (oneWay S)]
  congr 1
  funext v w
  simp [oneWay, and_comm]

private def gap {V : Type} (x : V → Fin 2) (v w : V) : ℝ :=
  |zeroVote (x v) - zeroVote (x w)|

private theorem gap_as_oneWay {V : Type} [Fintype V] (x : V → Fin 2) (v w : V) :
    gap x v w = oneWay (opinionZeroSet x) v w + oneWay (opinionZeroSet x) w v := by
  by_cases hv : x v = 0 <;> by_cases hw : x w = 0 <;>
    norm_num [gap, zeroVote, oneWay, opinionZeroSet, hv, hw]

private theorem cut_as_gap {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ) (x : V → Fin 2) :
    2 * T.cut t (opinionZeroSet x) = edgeSum T t (gap x) := by
  have hgap : gap x = fun v w => oneWay (opinionZeroSet x) v w + oneWay (opinionZeroSet x) w v :=
    funext fun v => funext (gap_as_oneWay x v)
  rw [hgap, edgeSum_add, edgeSum_swap T t (oneWay (opinionZeroSet x)), ← cut_as_oneWay]
  ring

private theorem minority_cut_eq {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ) (x : V → Fin 2) :
    T.cut t (minoritySet T x) = T.cut t (opinionZeroSet x) := by
  unfold minoritySet
  split_ifs
  · rfl
  · exact cut_compl T t _

private theorem cut_change_le {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ)
    (x y : V → Fin 2) :
    |T.cut t (minoritySet T y) - T.cut t (minoritySet T x)| ≤
      ∑ v, (T.d v : ℝ) * |zeroVote (y v) - zeroVote (x v)| := by
  let r (v : V) := |zeroVote (y v) - zeroVote (x v)|
  have hbound (v w : V) : |gap y v w - gap x v w| ≤ r v + r w := by
    unfold gap
    refine (abs_abs_sub_abs_le_abs_sub (zeroVote (y v) - zeroVote (y w))
      (zeroVote (x v) - zeroVote (x w))).trans ?_
    rw [show zeroVote (y v) - zeroVote (y w) - (zeroVote (x v) - zeroVote (x w)) =
      (zeroVote (y v) - zeroVote (x v)) - (zeroVote (y w) - zeroVote (x w)) by ring]
    simpa only [r, sub_zero, zero_sub, abs_neg] using abs_sub_le (zeroVote (y v) - zeroVote (x v)) 0
      (zeroVote (y w) - zeroVote (x w))
  have hsum : |edgeSum T t (gap y) - edgeSum T t (gap x)| ≤ edgeSum T t (fun v w => r v + r w) := by
    unfold edgeSum
    simp_rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun v _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => hbound v w)
  rw [edgeSum_add, edgeSum_swap T t (fun v _ => r v), edgeSum_weight,
    ← cut_as_gap, ← cut_as_gap, ← mul_sub,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsum
  simpa only [minority_cut_eq] using (show
    |T.cut t (opinionZeroSet y) - T.cut t (opinionZeroSet x)| ≤ _ by linarith)

private theorem expected_flip {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ)
    (x : V → Fin 2) (v : V) :
    ∫ y, |zeroVote (y v) - zeroVote (x v)| ∂stepLaw T t x =
      (∑ w ∈ (T.G t).neighborFinset v, gap x v w) / (2 * T.d v) := by
  let ν := stepLaw T t x
  have : IsProbabilityMeasure ν := inferInstance
  let f (y : V → Fin 2) := zeroVote (y v)
  let N := (T.G t).neighborFinset v
  have hmp := measurePreserving_eval (μ := fun v => (vertexLaw T t x v).toMeasure) v
  change MeasurePreserving (Function.eval v) ν (vertexLaw T t x v).toMeasure at hmp
  have hmap := integral_map (μ := ν) hmp.measurable.aemeasurable
    (measurable_of_finite zeroVote).aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  have hmean : ∫ y, f y ∂ν = (zeroVote (x v) + (∑ w ∈ N, zeroVote (x w)) / T.d v) / 2 :=
    hmap.symm.trans (vertexLaw_zero_vote T t x v)
  have hd : (T.d v : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (T.one_le_d v))
  have hN : (N.card : ℝ) = T.d v := by simp [N, T.degree_eq]
  by_cases hv : x v = 0
  · have hf (y : V → Fin 2) : |zeroVote (y v) - zeroVote (x v)| = 1 - f y := by
      by_cases hy : y v = 0 <;> norm_num [zeroVote, hv, hy, f]
    have hg (w : V) : gap x v w = 1 - zeroVote (x w) := by
      by_cases hw : x w = 0 <;> norm_num [gap, zeroVote, hv, hw]
    change (∫ y, |zeroVote (y v) - zeroVote (x v)| ∂ν) = _
    simp_rw [hf, hg]
    rw [integral_sub (integrable_const _) (Integrable.of_finite (f := f)), hmean,
      Finset.sum_sub_distrib]
    rw [show zeroVote (x v) = 1 from if_pos hv]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    change 1 - (1 + (∑ w ∈ N, zeroVote (x w)) / T.d v) / 2 =
      ((N.card : ℝ) - ∑ w ∈ N, zeroVote (x w)) / (2 * T.d v)
    rw [hN]
    field_simp <;> ring
  · have hf (y : V → Fin 2) : |zeroVote (y v) - zeroVote (x v)| = f y := by
      by_cases hy : y v = 0 <;> norm_num [zeroVote, hv, hy, f]
    have hg (w : V) : gap x v w = zeroVote (x w) := by
      by_cases hw : x w = 0 <;> norm_num [gap, zeroVote, hv, hw]
    change (∫ y, |zeroVote (y v) - zeroVote (x v)| ∂ν) = _
    simp_rw [hf, hg]
    rw [hmean]
    simp [zeroVote, hv]
    ring

private theorem expected_cut_change {V : Type} [Fintype V] (T : TemporalGraph V) (t j : ℕ)
    (x : V → Fin 2) :
    ∫ y, |T.cut t (minoritySet T y) - T.cut t (minoritySet T x)| ∂stepLaw T j x ≤
      T.cut j (minoritySet T x) := by
  let f (v : V) (y : V → Fin 2) := |zeroVote (y v) - zeroVote (x v)|
  calc
    (∫ y, |T.cut t (minoritySet T y) - T.cut t (minoritySet T x)| ∂stepLaw T j x) ≤
        ∫ y, ∑ v, (T.d v : ℝ) * f v y ∂stepLaw T j x :=
      integral_mono Integrable.of_finite Integrable.of_finite fun y => cut_change_le T t x y
    _ = (edgeSum T j (gap x)) / 2 := by
      rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      simp_rw [integral_const_mul, f, expected_flip]
      unfold edgeSum
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hd : (T.d v : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (T.one_le_d v))
      field_simp
    _ = T.cut j (minoritySet T x) := by rw [minority_cut_eq, ← cut_as_gap]; ring

theorem solution {V : Type} [Fintype V] (T : TemporalGraph V) (σ₀ : V → Fin 2) (t j : ℕ) :
    (voterLaw T 2 σ₀)[fun ω => |T.cut t (minoritySet T (ω (j + 1))) - T.cut t (minoritySet T (ω j))|
        | Filtration.piLE (X := fun _ : ℕ => V → Fin 2) j]
      ≤ᵐ[voterLaw T 2 σ₀] fun ω => T.cut j (minoritySet T (ω j)) := by
  filter_upwards [voterLaw_condExp_pair T σ₀ j
    (fun x y => |T.cut t (minoritySet T y) - T.cut t (minoritySet T x)|)] with ω hω
  rw [hω]
  exact expected_cut_change T t j (ω j)
