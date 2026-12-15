-- Prove2me | solution 1 for MartingaleHT.InfiniteServer.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:20:32.696405+00:00
-- url     : https://prove2.me/submissions/86e86e46-45d3-44ba-afb5-fa745990a7c5

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Definitions.hex_1a.hex_93.Def_ErlangA_Diffusion_SDE
import Definitions.hex_32.hex_d9.Def_ErlangA_Diffusion_Queue
import Definitions.hex_bc.hex_f2.Def_MartingaleHT_InfiniteServer_Model
import Definitions.hex_21.hex_a1.Def_MartingaleHT_InfiniteServer_Toolkit

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

open MartingaleHT.InfiniteServer BellWilliams2001.ThresholdPolicy ManyServerQED.Scheduling
  ErlangA.Diffusion

namespace L58

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓖 : ℝ≥0 → MeasurableSpace Ω} {M V : ℝ≥0 → Ω → ℝ}

/-- the discrete filtration along a monotone grid -/
def gridFilt (h : IsPQV 𝓖 P M V) (t : ℕ → ℝ≥0) (ht : Monotone t) : Filtration ℕ mΩ :=
  ⟨fun i => 𝓖 (t i), fun _ _ hab => h.1.1 (ht hab), fun i => h.1.2.1 (t i)⟩

lemma mart_X (h : IsPQV 𝓖 P M V) (t : ℕ → ℝ≥0) (ht : Monotone t) :
    Martingale (fun i => M (t i)) (gridFilt h t ht) P :=
  ⟨fun i => h.1.2.2.1 (t i), fun i j hij => h.1.2.2.2.2 (t i) (t j) (ht hij)⟩

lemma mart_G (h : IsPQV 𝓖 P M V) (t : ℕ → ℝ≥0) (ht : Monotone t) :
    Martingale (fun i ω => M (t i) ω ^ 2 - V (t i) ω) (gridFilt h t ht) P :=
  ⟨fun i => h.2.2.2.2.2.2.2.2.2.1 (t i),
    fun i j hij => h.2.2.2.2.2.2.2.2.2.2.2 (t i) (t j) (ht hij)⟩

lemma sub_V (h : IsPQV 𝓖 P M V) (t : ℕ → ℝ≥0) (ht : Monotone t) :
    Submartingale (fun i => V (t i)) (gridFilt h t ht) P := by
  refine ⟨fun i => h.2.2.1 (t i), fun i j hij => ?_, fun i => h.2.2.2.2.2.2.1 (t i)⟩
  have h1 : P[V (t i) | gridFilt h t ht i] = V (t i) :=
    condExp_of_stronglyMeasurable ((gridFilt h t ht).le i) (h.2.2.1 (t i))
      (h.2.2.2.2.2.2.1 (t i))
  calc V (t i) = P[V (t i) | gridFilt h t ht i] := h1.symm
    _ ≤ᵐ[P] P[V (t j) | gridFilt h t ht i] := by
      apply condExp_mono (h.2.2.2.2.2.2.1 (t i)) (h.2.2.2.2.2.2.1 (t j))
      exact Eventually.of_forall fun ω => h.2.2.2.2.1 ω (ht hij)

lemma sub_X2 (h : IsPQV 𝓖 P M V) (t : ℕ → ℝ≥0) (ht : Monotone t) :
    Submartingale (fun i ω => M (t i) ω ^ 2) (gridFilt h t ht) P := by
  have := (sub_V h t ht).add_martingale (mart_G h t ht)
  have heq : (fun i ω => M (t i) ω ^ 2) =
      (fun i => V (t i)) + fun i ω => M (t i) ω ^ 2 - V (t i) ω := by
    funext i ω; simp
  rw [heq]; exact this


lemma sv_coe {β : Type*} (u : ℕ → Ω → β) (k : Ω → ℕ) (ω : Ω) :
    stoppedValue u (fun ω => ((k ω : ℕ) : WithTop ℕ)) ω = u (k ω) ω := rfl

lemma sp_coe {β : Type*} (u : ℕ → Ω → β) (k : Ω → ℕ) (i : ℕ) (ω : Ω) :
    stoppedProcess u (fun ω => ((k ω : ℕ) : WithTop ℕ)) i ω = u (min i (k ω)) ω := by
  unfold stoppedProcess
  rcases le_total i (k ω) with h | h
  · have h' : ((i : ℕ) : WithTop ℕ) ≤ ((k ω : ℕ) : WithTop ℕ) := by exact_mod_cast h
    simp [h]; rfl
  · have h' : ((k ω : ℕ) : WithTop ℕ) ≤ ((i : ℕ) : WithTop ℕ) := by exact_mod_cast h
    simp [h]; rfl


/-- oscillation of `V` along the grid -/
noncomputable def osc (V : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (N : ℕ) (hN : 1 ≤ N) (ω : Ω) : ℝ :=
  (Finset.range N).sup' (by simp; omega) (fun i => V (t (i + 1)) ω - V (t i) ω)

lemma grid_bound (h : IsPQV 𝓖 P M V) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) (N : ℕ) (hN : 1 ≤ N) (δ c : ℝ) (hδ : 0 < δ)
    (hc : 0 < c) :
    P {ω | ∃ i ≤ N, c < |M (t i) ω|} ≤ P {ω | δ ≤ V (t N) ω} +
      ENNReal.ofReal ((δ + ∫ ω, osc V t N hN ω ∂P) / c ^ 2) := by
  classical
  set F := gridFilt h t ht with hF
  have hGle : ∀ t, 𝓖 t ≤ mΩ := h.1.2.1
  have hX2 := sub_X2 h t ht
  have hGm := mart_G h t ht
  obtain ⟨_, hMem, hVad, hVcont, hVmono, hVnn, hVint, _⟩ := h
  let hit : Ω → ℕ := hittingBtwn (fun i ω => V (t i) ω) (Set.Ici δ) 0 N
  let ρ : Ω → WithTop ℕ := fun ω => ((hit ω : ℕ) : WithTop ℕ)
  have hρ : IsStoppingTime F ρ :=
    Adapted.isStoppingTime_hittingBtwn (fun i => (hVad (t i)).measurable) measurableSet_Ici
  have hle : ∀ ω, hit ω ≤ N := fun ω => hittingBtwn_le ω
  have hbdd : ∀ ω, ρ ω ≤ ((N : ℕ) : WithTop ℕ) := fun ω => by simp only [ρ]; exact_mod_cast hle ω
  -- oscillation facts
  have hosc_nn : ∀ ω, 0 ≤ osc V t N hN ω := by
    intro ω
    have h0 : (0 : ℕ) ∈ Finset.range N := by simp; omega
    exact le_trans (sub_nonneg.2 (hVmono ω (ht (Nat.le_succ 0))))
      (Finset.le_sup' (fun i => V (t (i + 1)) ω - V (t i) ω) h0)
  have hosc_le : ∀ ω, osc V t N hN ω ≤ V (t N) ω := by
    intro ω
    apply Finset.sup'_le
    intro i hi
    simp at hi
    have := hVnn (t i) ω
    have := hVmono ω (ht (show i + 1 ≤ N by omega))
    linarith
  have hosc_meas : Measurable (osc V t N hN) := by
    have : osc V t N hN = (Finset.range N).sup' (by simp; omega)
        (fun i ω => V (t (i + 1)) ω - V (t i) ω) := by
      funext ω; simp [osc, Finset.sup'_apply]
    rw [this]
    apply Finset.measurable_sup'
    intro i _
    exact ((hVad (t (i+1))).measurable.mono (hGle _) le_rfl).sub
      ((hVad (t i)).measurable.mono (hGle _) le_rfl)
  have hosc_int : Integrable (osc V t N hN) P :=
    Integrable.mono' (hVint (t N)) hosc_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hosc_nn ω)]; exact hosc_le ω)
  have hkey : ∀ ω, V (t (hit ω)) ω - V (t 0) ω ≤ δ + osc V t N hN ω := by
    intro ω
    rcases Nat.eq_zero_or_pos (hit ω) with h0 | hpos
    · rw [h0]; simp; linarith [hosc_nn ω]
    · obtain ⟨j, hj⟩ : ∃ j, hit ω = j + 1 := ⟨hit ω - 1, by omega⟩
      have hlt : j < hit ω := by omega
      have hnot : V (t j) ω ∉ Set.Ici δ := notMem_of_lt_hittingBtwn (u := fun i ω => V (t i) ω) (s := Set.Ici δ) (m := N) hlt (Nat.zero_le j)
      simp only [Set.mem_Ici, not_le] at hnot
      have hjN : j + 1 ≤ N := hj ▸ hle ω
      have hjr : j ∈ Finset.range N := by simp; omega
      have h1 : V (t (j + 1)) ω - V (t j) ω ≤ osc V t N hN ω :=
        Finset.le_sup' (fun i => V (t (i + 1)) ω - V (t i) ω) hjr
      have h0' := hVnn (t 0) ω
      rw [hj]; linarith
  have hX2int : ∀ i, Integrable (fun ω => M (t i) ω ^ 2) P := fun i => (hMem (t i)).integrable_sq
  have hVi : ∀ i, Integrable (fun ω => V (t i) ω) P := fun i => hVint (t i)
  have hMhit : Integrable (fun ω => M (t (hit ω)) ω ^ 2) P :=
    integrable_stoppedValue ℕ hρ hX2int hbdd
  have hVhit : Integrable (fun ω => V (t (hit ω)) ω) P :=
    integrable_stoppedValue ℕ hρ hVi hbdd
  have hos := hGm.neg.submartingale.expected_stoppedValue_mono
    (isStoppingTime_const F 0) hρ
    (fun ω => show ((0:ℕ) : WithTop ℕ) ≤ ((hit ω : ℕ) : WithTop ℕ) from
      WithTop.coe_le_coe.2 (Nat.zero_le _)) hbdd
  have hos' : ∫ ω, -(M (t 0) ω ^ 2 - V (t 0) ω) ∂P ≤
      ∫ ω, -(M (t (hit ω)) ω ^ 2 - V (t (hit ω)) ω) ∂P := hos
  rw [integral_neg, integral_neg, integral_sub (hX2int 0) (hVi 0),
    integral_sub hMhit hVhit] at hos'
  have hA0 : ∫ ω, M (t 0) ω ^ 2 ∂P = 0 := by
    rw [ht0]
    have : (fun ω => M 0 ω ^ 2) =ᵐ[P] fun _ => (0:ℝ) := by
      filter_upwards [hM0] with ω hω; simp [hω]
    rw [integral_congr_ae this]; simp
  have hdiff : ∫ ω, (V (t (hit ω)) ω - V (t 0) ω) ∂P ≤ ∫ ω, (δ + osc V t N hN ω) ∂P :=
    integral_mono (hVhit.sub (hVi 0)) ((integrable_const δ).add hosc_int) hkey
  rw [integral_sub hVhit (hVi 0), integral_add (integrable_const δ) hosc_int] at hdiff
  simp only [integral_const, probReal_univ, one_smul] at hdiff
  have hA : ∫ ω, M (t (hit ω)) ω ^ 2 ∂P ≤ δ + ∫ ω, osc V t N hN ω ∂P := by linarith
  -- maximal inequality
  let f := stoppedProcess (fun i ω => M (t i) ω ^ 2) ρ
  have hf : Submartingale f F P := hX2.stoppedProcess hρ
  have hfi : ∀ i ω, f i ω = M (t (min i (hit ω))) ω ^ 2 := fun i ω => sp_coe _ hit i ω
  have hfnn : 0 ≤ f := fun i ω => by rw [hfi]; positivity
  have hc2 : (0:ℝ) ≤ c ^ 2 := by positivity
  have hmax := maximal_ineq hf hfnn (ε := ⟨c ^ 2, hc2⟩) N
  set A := {ω | ((⟨c ^ 2, hc2⟩ : ℝ≥0) : ℝ) ≤
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k => f k ω} with hAdef
  have hfN : ∀ ω, f N ω = M (t (hit ω)) ω ^ 2 := by
    intro ω; rw [hfi, min_eq_right (hle ω)]
  have hset : ∫ ω in A, f N ω ∂P ≤ δ + ∫ ω, osc V t N hN ω ∂P := by
    refine le_trans (setIntegral_le_integral (hf.integrable N)
      (Eventually.of_forall fun ω => hfnn N ω)) ?_
    simp_rw [hfN]; exact hA
  have hPA : P A ≤ ENNReal.ofReal ((δ + ∫ ω, osc V t N hN ω ∂P) / c ^ 2) := by
    have hc2' : 0 < c ^ 2 := by positivity
    rw [ENNReal.ofReal_div_of_pos hc2', ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hc2').ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    have : ENNReal.ofReal (c ^ 2) = ((show ℝ≥0 from ⟨c ^ 2, hc2⟩) : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal hc2
    rw [this]
    exact hmax.trans (ENNReal.ofReal_le_ofReal hset)
  calc P {ω | ∃ i ≤ N, c < |M (t i) ω|}
      ≤ P ({ω | δ ≤ V (t N) ω} ∪ A) := by
        apply measure_mono
        rintro ω ⟨i, hi, hci⟩
        by_cases hV : δ ≤ V (t N) ω
        · exact Or.inl hV
        · right
          have hhit : hit ω = N := by
            simp only [hit, hittingBtwn]
            rw [if_neg]
            push Not
            intro j hj
            simp only [Set.mem_Ici, not_le]
            exact lt_of_le_of_lt (hVmono ω (ht hj.2)) (not_le.1 hV)
          show ((⟨c ^ 2, hc2⟩ : ℝ≥0) : ℝ) ≤ _
          refine le_trans ?_ (Finset.le_sup' (fun k => f k ω)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
          show c ^ 2 ≤ _
          rw [hfi, hhit, min_eq_left hi]
          have := abs_nonneg (M (t i) ω)
          nlinarith [sq_abs (M (t i) ω)]
    _ ≤ P {ω | δ ≤ V (t N) ω} + P A := measure_union_le _ _
    _ ≤ _ := by gcongr


lemma osc_nn' (h : IsPQV 𝓖 P M V) (t : ℕ → ℝ≥0) (ht : Monotone t) (N : ℕ) (hN : 1 ≤ N)
    (ω : Ω) : 0 ≤ osc V t N hN ω := by
  have h0 : (0 : ℕ) ∈ Finset.range N := by simp; omega
  exact le_trans (sub_nonneg.2 (h.2.2.2.2.1 ω (ht (Nat.le_succ 0))))
    (Finset.le_sup' (fun i => V (t (i + 1)) ω - V (t i) ω) h0)

lemma osc_le' (h : IsPQV 𝓖 P M V) (t : ℕ → ℝ≥0) (ht : Monotone t) (N : ℕ) (hN : 1 ≤ N)
    (ω : Ω) : osc V t N hN ω ≤ V (t N) ω := by
  apply Finset.sup'_le
  intro i hi
  simp at hi
  have := h.2.2.2.2.2.1 (t i) ω
  have := h.2.2.2.2.1 ω (ht (show i + 1 ≤ N by omega))
  linarith

lemma osc_meas' (h : IsPQV 𝓖 P M V) (t : ℕ → ℝ≥0) (N : ℕ) (hN : 1 ≤ N) :
    Measurable (osc V t N hN) := by
  have : osc V t N hN = (Finset.range N).sup' (by simp; omega)
      (fun i ω => V (t (i + 1)) ω - V (t i) ω) := by
    funext ω; simp [osc, Finset.sup'_apply]
  rw [this]
  apply Finset.measurable_sup'
  intro i _
  exact ((h.2.2.1 (t (i+1))).measurable.mono (h.1.2.1 _) le_rfl).sub
    ((h.2.2.1 (t i)).measurable.mono (h.1.2.1 _) le_rfl)

/-- dyadic grid on `[0, T]` -/
noncomputable def tk (T : ℝ) (k i : ℕ) : ℝ≥0 := (T * (min i (2 ^ k) : ℕ) / 2 ^ k).toNNReal

lemma tk_mono (T : ℝ) (hT : 0 < T) (k : ℕ) : Monotone (tk T k) := by
  intro i j hij
  unfold tk
  apply Real.toNNReal_le_toNNReal
  have : ((min i (2 ^ k) : ℕ) : ℝ) ≤ (min j (2 ^ k) : ℕ) := by
    exact_mod_cast min_le_min_right _ hij
  have h2 : (0:ℝ) < 2 ^ k := by positivity
  rw [div_le_div_iff_of_pos_right h2]
  exact mul_le_mul_of_nonneg_left this hT.le

lemma tk_zero (T : ℝ) (k : ℕ) : tk T k 0 = 0 := by simp [tk]

lemma tk_N (T : ℝ) (k : ℕ) : tk T k (2 ^ k) = T.toNNReal := by
  unfold tk
  congr 1
  simp only [min_self]
  push_cast
  field_simp

lemma tk_val (T : ℝ) (hT : 0 < T) (k i : ℕ) (hi : i ≤ 2 ^ k) :
    ((tk T k i : ℝ≥0) : ℝ) = T * i / 2 ^ k := by
  unfold tk
  rw [min_eq_left hi, Real.coe_toNNReal]
  positivity

lemma osc_tendsto (h : IsPQV 𝓖 P M V) (T : ℝ) (hT : 0 < T) (ω : Ω) :
    Tendsto (fun k => osc V (tk T k) (2 ^ k) Nat.one_le_two_pow ω) atTop (𝓝 0) := by
  have hcont : Continuous (fun u : ℝ => V u.toNNReal ω) :=
    (h.2.2.2.1 ω).comp continuous_real_toNNReal
  have huc := (isCompact_Icc (a := (0:ℝ)) (b := T)).uniformContinuousOn_of_continuous
    hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨d, hd, hdu⟩ := huc (η / 2) (by positivity)
  have hmesh : Tendsto (fun k : ℕ => T * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hmesh) d hd
  refine ⟨K, fun k hk => ?_⟩
  have hmk := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hmk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (osc_nn' h _ (tk_mono T hT k) _ _ ω)]
  refine lt_of_le_of_lt ?_ (half_lt_self hη)
  apply Finset.sup'_le
  intro i hi
  simp only [Finset.mem_range] at hi
  have e1 := tk_val T hT k i hi.le
  have e2 := tk_val T hT k (i + 1) hi
  have h2 : (0:ℝ) < 2 ^ k := by positivity
  have hx : T * i / 2 ^ k ∈ Set.Icc 0 T := by
    constructor
    · positivity
    · rw [div_le_iff₀ h2]
      have : (i : ℝ) ≤ 2 ^ k := by exact_mod_cast hi.le
      nlinarith
  have hy : T * ((i + 1 : ℕ) : ℝ) / 2 ^ k ∈ Set.Icc 0 T := by
    constructor
    · positivity
    · rw [div_le_iff₀ h2]
      have : ((i + 1 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast hi
      nlinarith
  have hdist : dist (T * ((i + 1 : ℕ) : ℝ) / 2 ^ k) (T * i / 2 ^ k) < d := by
    rw [Real.dist_eq]
    have : T * ((i + 1 : ℕ) : ℝ) / 2 ^ k - T * i / 2 ^ k = T * (1 / 2) ^ k := by
      push_cast; rw [one_div_pow]; field_simp; ring
    rw [this, abs_of_pos (by positivity)]
    exact hmk
  have := hdu _ hy _ hx hdist
  rw [Real.dist_eq] at this
  have hv1 : V (tk T k (i + 1)) ω = V (T * ((i + 1 : ℕ) : ℝ) / 2 ^ k).toNNReal ω := by
    rw [← e2, Real.toNNReal_coe]
  have hv2 : V (tk T k i) ω = V (T * i / 2 ^ k).toNNReal ω := by
    rw [← e1, Real.toNNReal_coe]
  rw [hv1, hv2]
  linarith [le_abs_self (V (T * ((i + 1 : ℕ) : ℝ) / 2 ^ k).toNNReal ω -
    V (T * i / 2 ^ k).toNNReal ω)]

lemma osc_int_tendsto (h : IsPQV 𝓖 P M V) (T : ℝ) (hT : 0 < T) :
    Tendsto (fun k => ∫ ω, osc V (tk T k) (2 ^ k) Nat.one_le_two_pow ω ∂P) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun k ω => osc V (tk T k) (2 ^ k) Nat.one_le_two_pow ω) (f := fun _ => (0:ℝ))
    (fun ω => V T.toNNReal ω)
    (fun k => (osc_meas' h _ _ _).aestronglyMeasurable) (h.2.2.2.2.2.2.1 _)
    (fun k => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (osc_nn' h _ (tk_mono T hT k) _ _ ω), ← tk_N T k]
      exact osc_le' h _ (tk_mono T hT k) _ _ ω)
    (Eventually.of_forall fun ω => osc_tendsto h T hT ω)
  simpa using this


lemma ceil_facts (T s : ℝ) (hT : 0 < T) (hs0 : 0 ≤ s) (hsT : s ≤ T) (k : ℕ) :
    ⌈s * 2 ^ k / T⌉₊ ≤ 2 ^ k ∧ s ≤ T * (⌈s * 2 ^ k / T⌉₊ : ℝ) / 2 ^ k ∧
      T * (⌈s * 2 ^ k / T⌉₊ : ℝ) / 2 ^ k ≤ s + T * (1 / 2) ^ k := by
  have h2 : (0:ℝ) < 2 ^ k := by positivity
  have hx0 : 0 ≤ s * 2 ^ k / T := by positivity
  have hc1 := Nat.le_ceil (s * 2 ^ k / T)
  have hc2 := Nat.ceil_lt_add_one hx0
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.ceil_le.2
    push_cast
    rw [div_le_iff₀ hT]
    nlinarith
  · rw [le_div_iff₀ h2]
    calc s * 2 ^ k = T * (s * 2 ^ k / T) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hc1 hT.le
  · rw [div_le_iff₀ h2, one_div_pow]
    have e : (s + T * (1 / 2 ^ k)) * 2 ^ k = T * (s * 2 ^ k / T + 1) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hc2.le hT.le

lemma sup_bound (h : IsPQV 𝓖 P M V) (hcad : ∀ ω, IsCadlag (fun t : ℝ => M t.toNNReal ω))
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (T : ℝ) (hT : 0 < T) (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) :
    P {ω | ENNReal.ofReal c < supDist (fun t (_ : Fin 1) => M t.toNNReal ω) 0 T} ≤
      P {ω | δ ≤ V T.toNNReal ω} + ENNReal.ofReal ((δ + 1) / c ^ 2) := by
  set E : ℕ → Set Ω := fun k => {ω | ∃ i ≤ 2 ^ k, c < |M (tk T k i) ω|} with hE
  set G : ℕ → Set Ω := fun K => ⋂ k, ⋂ (_ : K ≤ k), E k with hG
  have hGmono : Monotone G := by
    intro a b hab ω hω
    simp only [G, Set.mem_iInter] at hω ⊢
    exact fun k hk => hω k (hab.trans hk)
  obtain ⟨K0, hK0⟩ := eventually_atTop.1
    ((osc_int_tendsto (P := P) h T hT).eventually (gt_mem_nhds one_pos))
  have hEk : ∀ k ≥ K0, P (E k) ≤
      P {ω | δ ≤ V T.toNNReal ω} + ENNReal.ofReal ((δ + 1) / c ^ 2) := by
    intro k hk
    have := grid_bound h hM0 (tk T k) (tk_mono T hT k) (tk_zero T k) (2 ^ k)
      Nat.one_le_two_pow δ c hδ hc
    rw [tk_N] at this
    refine this.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
    have := hK0 k hk
    gcongr
  have hsub : {ω | ENNReal.ofReal c < supDist (fun t (_ : Fin 1) => M t.toNNReal ω) 0 T} ⊆
      ⋃ K, G K := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, supDist] at hω
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 hω
    obtain ⟨hsI, hlt⟩ := lt_iSup_iff.1 hs
    simp only [Fin.sum_univ_one, Pi.zero_apply, sub_zero] at hlt
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc.le] at hlt
    let g : ℕ → ℝ := fun k => T * (⌈s * 2 ^ k / T⌉₊ : ℝ) / 2 ^ k
    have hmesh : Tendsto (fun k : ℕ => s + T * (1 / 2 : ℝ) ^ k) atTop (𝓝 s) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T).const_add s
    have hg : Tendsto g atTop (𝓝[≥] s) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k =>
        (ceil_facts T s hT hsI.1 hsI.2 k).2.1⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmesh
        (fun k => (ceil_facts T s hT hsI.1 hsI.2 k).2.1)
        (fun k => (ceil_facts T s hT hsI.1 hsI.2 k).2.2)
    have hcomp := ((continuous_abs.tendsto _).comp (((hcad ω).1 s hsI.1).tendsto.comp hg))
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hcomp.eventually (lt_mem_nhds hlt))
    refine Set.mem_iUnion.2 ⟨K, ?_⟩
    simp only [G, E, Set.mem_iInter, Set.mem_ofPred_eq]
    intro k hk
    refine ⟨⌈s * 2 ^ k / T⌉₊, (ceil_facts T s hT hsI.1 hsI.2 k).1, ?_⟩
    have := hK k hk
    have htk : tk T k ⌈s * 2 ^ k / T⌉₊ = (g k).toNNReal := by
      unfold tk
      rw [min_eq_left (ceil_facts T s hT hsI.1 hsI.2 k).1]
    rw [htk]
    exact this
  calc _ ≤ P (⋃ K, G K) := measure_mono hsub
    _ = ⨆ K, P (G K) := hGmono.measure_iUnion
    _ ≤ _ := by
      refine iSup_le fun K => le_trans (measure_mono ?_) (hEk (max K K0) (le_max_right _ _))
      intro ω hω
      simp only [G, Set.mem_iInter] at hω
      exact hω _ (le_max_left _ _)

end L58

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓖 : ℕ → ℝ≥0 → MeasurableSpace Ω) (M V : ℕ → ℝ≥0 → Ω → ℝ)
    (hPQV : ∀ n : ℕ, 1 ≤ n → IsPQV (𝓖 n) P (M n) (V n))
    (hcad : ∀ n : ℕ, 1 ≤ n → ∀ ω, IsCadlag (fun t : ℝ => M n t.toNNReal ω))
    (hM0 : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, M n 0 ω = 0)
    (hV : ∀ T : ℝ, 0 < T → IsSBReal P (fun n ω => V n T.toNNReal ω)) :
    IsSBD P (fun n ω (t : ℝ) (_ : Fin 1) => M n t.toNNReal ω) := by
  intro T hT ε hε
  obtain ⟨c0, hc0⟩ := hV T hT (ε / 2) (by positivity)
  set δ : ℝ := max c0 0 + 1 with hδdef
  have hδ : 0 < δ := by positivity
  set c : ℝ := Real.sqrt (2 * (δ + 1) / ε) + 1 with hcdef
  have hc : 0 < c := by positivity
  refine ⟨c, fun n hn => ?_⟩
  have hb := L58.sup_bound (hPQV n hn) (hcad n hn) (hM0 n hn) T hT δ c hδ hc
  refine hb.trans ?_
  have h1 : P {ω | δ ≤ V n T.toNNReal ω} ≤ ENNReal.ofReal (ε / 2) := by
    refine (measure_mono ?_).trans (hc0 n hn)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have : c0 < δ := by rw [hδdef]; linarith [le_max_left c0 0]
    exact lt_of_lt_of_le this (hω.trans (le_abs_self _))
  have h2 : (δ + 1) / c ^ 2 ≤ ε / 2 := by
    have hs := Real.sq_sqrt (show 0 ≤ 2 * (δ + 1) / ε by positivity)
    have hsq := Real.sqrt_nonneg (2 * (δ + 1) / ε)
    have h3 : 2 * (δ + 1) / ε ≤ c ^ 2 := by rw [hcdef]; nlinarith
    rw [div_le_iff₀ hε] at h3
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add h1 (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
