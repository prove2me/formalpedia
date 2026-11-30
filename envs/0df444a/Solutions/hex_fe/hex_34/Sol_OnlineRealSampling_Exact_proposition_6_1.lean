-- Prove2me | solution 1 for OnlineRealSampling.Exact.proposition_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:00:11.32532+00:00
-- url     : https://prove2.me/submissions/ca535c71-863c-4d53-a3a1-bb1584ae74b4

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online
import Theorems.hex_1d.hex_53.Thm_OnlineRealSampling_Exact_Aux_online_law
import Theorems.hex_ee.hex_b8.Thm_OnlineRealSampling_Exact_Aux_online_pointwise
import Theorems.hex_5b.hex_ef.Thm_OnlineRealSampling_Exact_Aux_online_measurable
import Theorems.hex_54.hex_f0.Thm_OnlineRealSampling_Exact_theorem_5_6
import Theorems.hex_89.hex_e5.Thm_OnlineRealSampling_Exact_Aux_sample_law
import Theorems.hex_df.hex_a5.Thm_OnlineRealSampling_Exact_Aux_sample_local
import Theorems.hex_99.hex_3a.Thm_OnlineRealSampling_Exact_Aux_recycle_fibre
import Theorems.hex_97.hex_18.Thm_OnlineRealSampling_Exact_proposition_5_4
import Theorems.hex_d4.hex_f5.Thm_OnlineRealSampling_Exact_proposition_5_2
open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact
namespace F14P61
instance fairBit_prob : IsProbabilityMeasure fairBit := by
  constructor
  simp [fairBit]
  exact ENNReal.inv_two_add_inv_two
instance coin_prob : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance
lemma stepMeasure_univ (m : ℕ) (hm : 1 ≤ m) : stepMeasure m Set.univ = 1 := by
  unfold stepMeasure
  rw [← Set.univ_prod_univ, Measure.prod_prod, show coinMeasure Set.univ = 1 from measure_univ,
    mul_one]
  unfold uniformNat
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  have : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  exact ENNReal.inv_mul_cancel this (ENNReal.natCast_ne_top m)
lemma step_z_lt (m : ℕ) : ∀ᵐ p ∂(stepMeasure m), p.1 < m := by
  rw [ae_iff]
  unfold stepMeasure
  have : {a : ℕ × (ℕ → Bool) | ¬ a.1 < m} = {z : ℕ | m ≤ z} ×ˢ Set.univ := by
    ext p; simp
  rw [this, Measure.prod_prod]
  unfold uniformNat
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero, mul_zero, zero_mul]
  intro z hz
  simp only [Finset.mem_range] at hz
  rw [Measure.dirac_apply]
  simp [Set.indicator, show ¬ m ≤ z by omega]
lemma measurableSet_of_prefix (T : ℕ) (S : Set (ℕ → Bool))
    (hS : ∀ ω ∈ S, ∀ ω' : ℕ → Bool, (∀ j, j < T → ω' j = ω j) → ω' ∈ S) : MeasurableSet S := by
  let π : (ℕ → Bool) → (Fin T → Bool) := fun ω j => ω j
  have hπ : Measurable π := measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  have : S = π ⁻¹' (π '' S) := by
    ext ω; constructor
    · intro h; exact ⟨ω, h, rfl⟩
    · rintro ⟨ω0, h0, he⟩
      apply hS ω0 h0
      intro j hj
      have := congrFun he ⟨j, hj⟩
      simpa [π] using this.symm
  rw [this]
  exact hπ (Set.toFinite _).measurableSet
lemma preimage_of_local {α : Type} (f : (ℕ → Bool) → Option α) (τ : α → ℕ)
    (hf : ∀ ω a, f ω = some a → ∀ ω' : ℕ → Bool, (∀ j, j < τ a → ω' j = ω j) → f ω' = some a)
    (S : Set (Option α)) : MeasurableSet (f ⁻¹' S) := by
  have hP : ∀ T, MeasurableSet {ω | ∃ a, f ω = some a ∧ τ a = T ∧ some a ∈ S} := by
    intro T
    apply measurableSet_of_prefix T
    rintro ω ⟨a, ha, hT, hS⟩ ω' h'
    exact ⟨a, hf ω a ha ω' (by rw [hT]; exact h'), hT, hS⟩
  have hQ : ∀ T, MeasurableSet {ω | ∃ a, f ω = some a ∧ τ a = T} := by
    intro T
    apply measurableSet_of_prefix T
    rintro ω ⟨a, ha, hT⟩ ω' h'
    exact ⟨a, hf ω a ha ω' (by rw [hT]; exact h'), hT⟩
  have hN : MeasurableSet {ω | f ω = none} := by
    have : {ω | f ω = none} = (⋃ T, {ω | ∃ a, f ω = some a ∧ τ a = T})ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists, not_and]
      constructor
      · intro h T a ha; simp [h] at ha
      · intro h
        cases hω : f ω with
        | none => rfl
        | some a => exact absurd rfl (h (τ a) a hω)
    rw [this]; exact (MeasurableSet.iUnion hQ).compl
  have : f ⁻¹' S = ({ω | f ω = none} ∩ {_ω | none ∈ S}) ∪
      ⋃ T, {ω | ∃ a, f ω = some a ∧ τ a = T ∧ some a ∈ S} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq,
      Set.mem_iUnion]
    cases hω : f ω with
    | none => simp
    | some a =>
      simp only [reduceCtorEq, false_and, Option.some.injEq, false_or]
      constructor
      · intro h; exact ⟨τ a, a, rfl, rfl, h⟩
      · rintro ⟨T, a', rfl, -, h⟩; exact h
  rw [this]
  exact (hN.inter (MeasurableSet.const _)).union (MeasurableSet.iUnion hP)
lemma sampleRun_bits (w : ℕ) (O : OracleAccess) (Z M Δ : ℕ) (ω : ℕ → Bool) (out : SampleOut)
    (h : sampleRun w O Z M Δ ω = some out) : out.usage.bits = out.T := by
  unfold sampleRun at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · cases h; rfl
lemma sample_pre (w : ℕ) (O : OracleAccess) (M Δ : ℕ) (S : Set (Option SampleOut)) :
    MeasurableSet {p : ℕ × (ℕ → Bool) | sampleOn w O M Δ p ∈ S} := by
  have : {p : ℕ × (ℕ → Bool) | sampleOn w O M Δ p ∈ S} =
      ⋃ z : ℕ, {z} ×ˢ ((fun ω => sampleRun w O z M Δ ω) ⁻¹' S) := by
    ext ⟨z, ω⟩; simp [sampleOn]
  rw [this]
  refine MeasurableSet.iUnion (fun z => (measurableSet_singleton z).prod ?_)
  exact preimage_of_local (fun ω => sampleRun w O z M Δ ω) (fun out => out.T)
    (fun ω a h ω' h' => Aux.sample_local w O z M Δ ω ω' a h h') S
lemma sample_meas {β : Type} [MeasurableSpace β] (w : ℕ) (O : OracleAccess) (M Δ : ℕ)
    (g : Option SampleOut → β) : Measurable (fun p : ℕ × (ℕ → Bool) => g (sampleOn w O M Δ p)) :=
  fun B _ => sample_pre w O M Δ (g ⁻¹' B)
lemma iteration_after (w : ℕ) (ε : ℝ) (O : OracleAccess) (ps : PState) (ω : ℕ → Bool)
    (rec : IterRecord) (h : iteration w ε O ps ω = some rec) :
    ∃ out, sampleRun w O ps.Z ps.M (schedule w ε ps).val.2 ω = some out ∧ rec.X = out.X ∧
      rec.usage.bits = out.T ∧
      rec.after = ⟨(schedule w ε ps).val.1, (schedule w ε ps).val.2, out.Z', out.M'⟩ := by
  dsimp only [iteration] at h
  split at h
  · simp at h
  · rename_i out hs
    cases h
    exact ⟨out, hs, rfl, sampleRun_bits w O _ _ _ ω out hs, rfl⟩
lemma iteration_local (w : ℕ) (ε : ℝ) (O : OracleAccess) (ps : PState) (ω : ℕ → Bool)
    (rec : IterRecord) (h : iteration w ε O ps ω = some rec) (ω' : ℕ → Bool)
    (h' : ∀ j, j < rec.usage.bits → ω' j = ω j) : iteration w ε O ps ω' = some rec := by
  obtain ⟨out, hs, -, hb, -⟩ := iteration_after w ε O ps ω rec h
  have hs' : sampleRun w O ps.Z ps.M (schedule w ε ps).val.2 ω' =
      sampleRun w O ps.Z ps.M (schedule w ε ps).val.2 ω := by
    rw [hs]; exact Aux.sample_local w O _ _ _ ω ω' out hs (by rw [← hb]; exact h')
  dsimp only [iteration] at h ⊢
  rw [hs']; exact h
lemma iteration_meas {β : Type} [MeasurableSpace β] (w : ℕ) (ε : ℝ) (O : OracleAccess)
    (ps : PState) (g : Option IterRecord → β) :
    Measurable (fun ω => g (iteration w ε O ps ω)) :=
  fun B _ => preimage_of_local (fun ω => iteration w ε O ps ω) (fun rec => rec.usage.bits)
    (fun ω a h ω' h' => iteration_local w ε O ps ω a h ω' h') (g ⁻¹' B)
lemma online_meas_fixed {β : Type} [MeasurableSpace β] (w : ℕ) (ε : ℝ)
    (orc : List ℕ → CDFOracle) (hv : ∀ h, (orc h).Valid) (n : ℕ) (g : Option OnlineState → β) :
    Measurable (fun ω => g (onlineRun w ε (fun h => (orc h).toOracleAccess) ω n)) := by
  have hA : AdmissibleEnv (fun (_ : Unit) => orc) :=
    ⟨fun _ h => hv h, fun _ _ => measurable_const, fun _ _ _ => measurable_const,
      fun _ _ _ => measurable_const⟩
  have := Aux.online_measurable w ε (fun (_ : Unit) => orc) hA n (fun _ o => g o)
    (fun _ => measurable_const)
  exact this.comp (measurable_prodMk_left (x := ()))
noncomputable def Hs (O : CDFOracle) (m : ℕ) (o : Option SampleOut) : ℝ≥0∞ :=
  match o with
  | none => 0
  | some out => ENNReal.ofReal ((out.T : ℝ) - lg (1 / pmf O.F out.X) - lg out.M' + lg m + 2)
lemma step_nonneg (w : ℕ) (O : CDFOracle) (hO : O.Valid) (z m Δ : ℕ) (hm : 1 ≤ m) (hmΔ : m ≤ Δ)
    (hΔ : 1000 ≤ Δ) (hz : z < m) (ω : ℕ → Bool) (out : SampleOut)
    (h : sampleRun w O.toOracleAccess z m Δ ω = some out) :
    0 ≤ (out.T : ℝ) - lg (1 / pmf O.F out.X) - lg out.M' + lg m + 2 := by
  obtain ⟨h16, -⟩ := proposition_5_2 w O hO m Δ z hm hmΔ hz ω out h
  have hΔpos : (0:ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hf : 0 < pmf O.F out.X := by
    by_contra hc
    push Not at hc
    have : (2:ℝ) ^ out.sv * m * pmf O.F out.X ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  obtain ⟨s, Um, Up, hfib, -⟩ := Aux.recycle_fibre w O hO m Δ hm hmΔ out.X hf
  obtain ⟨hs, -, -, hT, -⟩ := hfib (z, ω) out h rfl
  have hM := ((proposition_5_4 w O hO m Δ hm hmΔ).1 z hz ω out h)
  have hM1 : (1:ℝ) ≤ out.M' := by exact_mod_cast (show 1 ≤ out.M' by omega)
  have hMΔ : (out.M' : ℝ) ≤ Δ := by exact_mod_cast hM.2
  have hTs : (out.sv : ℝ) ≤ out.T := by
    rw [hT, ← hs]; exact_mod_cast le_max_right _ _
  have hlog : lg ((Δ:ℝ)/4) ≤ lg ((2:ℝ) ^ out.sv * m * pmf O.F out.X) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) h16
  unfold lg at hlog ⊢
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    Real.logb_div (by positivity) (by norm_num)] at hlog
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [one_div, Real.logb_inv]
  have hMl : Real.logb 2 out.M' ≤ Real.logb 2 Δ :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hMΔ
  rw [h4] at hlog
  linarith
lemma step_bound (w : ℕ) (O : CDFOracle) (hO : O.Valid) (m Δ : ℕ) (hm : 1 ≤ m) (hmΔ : m ≤ Δ)
    (hΔ : 1000 ≤ Δ) :
    ∫⁻ p, Hs O m (sampleOn w O.toOracleAccess m Δ p) ∂(stepMeasure m) ≤
      ENNReal.ofReal (48 * (lg Δ / Δ) + 2) := by
  set μ := stepMeasure m with hμ
  have : IsFiniteMeasure μ := ⟨by rw [hμ, stepMeasure_univ m hm]; exact ENNReal.one_lt_top⟩
  set E : ℕ → Set (ℕ × (ℕ → Bool)) := fun x => sampleEvent w O.toOracleAccess m Δ x with hE
  have hEm : ∀ x, MeasurableSet (E x) := by
    intro x
    convert sample_pre w O.toOracleAccess m Δ {o | ∃ out, o = some out ∧ out.X = x} using 1
    ext p; simp [hE, sampleEvent]
  have hcov : ∀ᵐ p ∂μ, p ∈ ⋃ x, E x := by
    have h0 := (Aux.sample_law w O hO m Δ hm).1
    rw [ae_iff]
    refine measure_mono_null ?_ h0
    intro p hp
    simp only [Set.mem_iUnion, not_exists] at hp
    show sampleOn w O.toOracleAccess m Δ p = none
    cases hs : sampleOn w O.toOracleAccess m Δ p with
    | none => rfl
    | some out => exact absurd (show p ∈ E out.X from ⟨out, hs, rfl⟩) (hp out.X)
  have hlgΔ : 0 ≤ lg (Δ:ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ Δ by omega))
  have hK : (0:ℝ) ≤ 48 * (lg Δ / Δ) + 2 := by positivity
  have hfib : ∀ x, ∫⁻ p in E x, Hs O m (sampleOn w O.toOracleAccess m Δ p) ∂μ ≤
      ENNReal.ofReal (48 * (lg Δ / Δ) + 2) * μ (E x) := by
    intro x
    rcases le_or_gt (pmf O.F x) 0 with hx | hx
    · have h0 : μ (E x) = 0 := by
        rw [hE, hμ, (Aux.sample_law w O hO m Δ hm).2 x, ENNReal.ofReal_eq_zero.2 hx]
      rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]; exact bot_le
    · obtain ⟨hI, hle⟩ := theorem_5_6 w O hO m Δ hm hmΔ hΔ x hx
      set h : ℕ × (ℕ → Bool) → ℝ := fun p => match sampleOn w O.toOracleAccess m Δ p with
        | some out => (out.T : ℝ) - lg out.M'
        | none => 0 with hh
      set c : ℝ := - lg (1 / pmf O.F x) + lg m + 2 with hc
      have hcongr : ∫⁻ p in E x, Hs O m (sampleOn w O.toOracleAccess m Δ p) ∂μ =
          ∫⁻ p in E x, ENNReal.ofReal (h p + c) ∂μ := by
        apply setLIntegral_congr_fun (hEm x)
        intro p hp
        obtain ⟨out, hs, hX⟩ := hp
        simp only [Hs, hh, hs, hc]
        rw [hX]; congr 1; ring
      have hIc : IntegrableOn (fun _ => c) (E x) μ := integrable_const c
      have hInt : IntegrableOn (fun p => h p + c) (E x) μ := hI.add hIc
      have hnn : 0 ≤ᵐ[μ.restrict (E x)] (fun p => h p + c) := by
        filter_upwards [ae_restrict_of_ae (step_z_lt m), ae_restrict_mem (hEm x)] with p hz hp
        obtain ⟨out, hs, hX⟩ := hp
        have := step_nonneg w O hO p.1 m Δ hm hmΔ hΔ hz p.2 out hs
        simp only [hh, hs, hc, Pi.zero_apply]
        rw [hX] at this; linarith
      have hadd : ∫ p in E x, (h p + c) ∂μ = ∫ p in E x, h p ∂μ + ∫ p in E x, c ∂μ :=
        integral_add hI hIc
      have hle2 : ∫ p in E x, h p ∂μ ≤
          (lg (1 / pmf O.F x) - lg m + 48 * lg Δ / Δ) * μ.real (E x) := hle
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hInt hnn, hadd, setIntegral_const]
      have hr : μ.real (E x) * c + (lg (1 / pmf O.F x) - lg m + 48 * lg Δ / Δ) * μ.real (E x)
          = (48 * (lg Δ / Δ) + 2) * μ.real (E x) := by rw [hc]; ring
      have hle' : ∫ p in E x, h p ∂μ + μ.real (E x) • c ≤ (48 * (lg Δ / Δ) + 2) * μ.real (E x) := by
        rw [smul_eq_mul]; linarith [hle2]
      calc ENNReal.ofReal (∫ p in E x, h p ∂μ + μ.real (E x) • c)
          ≤ ENNReal.ofReal ((48 * (lg Δ / Δ) + 2) * μ.real (E x)) := ENNReal.ofReal_le_ofReal hle'
        _ = ENNReal.ofReal (48 * (lg Δ / Δ) + 2) * μ (E x) := by
          rw [ENNReal.ofReal_mul hK, ofReal_measureReal (measure_ne_top _ _)]
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro x y hxy
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨o1, h1, hx⟩ ⟨o2, h2, hy⟩
    rw [h1] at h2
    cases h2
    exact hxy (hx.symm.trans hy)
  calc ∫⁻ p, Hs O m (sampleOn w O.toOracleAccess m Δ p) ∂μ
      = ∫⁻ p in ⋃ x, E x, Hs O m (sampleOn w O.toOracleAccess m Δ p) ∂μ := by
        rw [Measure.restrict_eq_self_of_ae_mem hcov]
    _ ≤ ∑' x, ∫⁻ p in E x, Hs O m (sampleOn w O.toOracleAccess m Δ p) ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' x, ENNReal.ofReal (48 * (lg Δ / Δ) + 2) * μ (E x) := ENNReal.tsum_le_tsum hfib
    _ = ENNReal.ofReal (48 * (lg Δ / Δ) + 2) * μ (⋃ x, E x) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hdisj hEm]
    _ ≤ ENNReal.ofReal (48 * (lg Δ / Δ) + 2) * 1 := by
        gcongr
        calc μ (⋃ x, E x) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := stepMeasure_univ m hm
    _ = _ := mul_one _
lemma tSched_succ (ε : ℝ) (n : ℕ) : tSched ε (n+1) =
    if ε * (tSched ε n : ℝ) < 0.1 then tSched ε n + 1 else tSched ε n := rfl
lemma tSched_mono (ε : ℝ) (n : ℕ) : tSched ε n ≤ tSched ε (n+1) := by
  rw [tSched_succ]; split_ifs <;> omega
lemma tSched_pos (ε : ℝ) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ tSched ε n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [tSched_succ]; simp [tSched]; norm_num
    · exact le_trans (ih h) (tSched_mono ε n)
lemma delta_ge (ε : ℝ) (n : ℕ) (hn : 1 ≤ n) : 1000 ≤ deltaSched ε n := by
  have h1 := tSched_pos ε n hn
  have h2 : 0 < Nat.clog 2 (tSched ε n + 2) := Nat.clog_pos (by norm_num) (by omega)
  unfold deltaSched Dval
  have : 5000 * 1 * 1 ≤ 5000 * tSched ε n * Nat.clog 2 (tSched ε n + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2
  omega
lemma run_succ (w : ℕ) (ε : ℝ) (orc : List ℕ → OracleAccess) (ω : ℕ → Bool) (n : ℕ)
    (st' : OnlineState) (h : onlineRun w ε orc ω (n+1) = some st') :
    ∃ st rec, onlineRun w ε orc ω n = some st ∧
      iteration w ε (orc (st.recs.map (·.X))) st.ps (fun j => ω (st.pos + j)) = some rec ∧
      st' = ⟨rec.after, st.pos + rec.usage.bits, st.recs ++ [rec]⟩ := by
  simp only [onlineRun] at h
  split at h
  · simp at h
  · rename_i st hst
    split at h
    · simp at h
    · rename_i rec hrec
      exact ⟨st, rec, hst, hrec, (Option.some.inj h).symm⟩
lemma surprisal_snoc {Ξ : Type} (env : Ξ → List ℕ → CDFOracle) (ξ : Ξ) (xs : List ℕ) (x : ℕ) :
    surprisal env ξ (xs ++ [x]) = surprisal env ξ xs + lg (1 / pmf (env ξ xs).F x) := by
  unfold surprisal
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [List.take_append_of_le_length (by omega), List.getD_append _ _ _ _ hi]
  · rw [List.take_append_of_le_length le_rfl, List.take_length,
      List.getD_append_right _ _ _ _ le_rfl]
    simp
noncomputable def Wr {Ξ : Type} (env : Ξ → List ℕ → CDFOracle) (ξ : Ξ) (n : ℕ)
    (st : OnlineState) : ℝ :=
  (st.pos : ℝ) - surprisal env ξ (st.recs.map (·.X)) - lg st.ps.M + 2 * n
noncomputable def Wfun (w : ℕ) (ε : ℝ) {Ξ : Type} (env : Ξ → List ℕ → CDFOracle) (ξ : Ξ)
    (n : ℕ) (ω : ℕ → Bool) : ℝ≥0∞ :=
  match onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n with
  | none => 0
  | some st => ENNReal.ofReal (Wr env ξ n st)
noncomputable def Gstep (w : ℕ) (ε : ℝ) {Ξ : Type} (env : Ξ → List ℕ → CDFOracle) (ξ : Ξ)
    (xs : List ℕ) (ps : PState) (ω : ℕ → Bool) : ℝ≥0∞ :=
  match iteration w ε (env ξ xs).toOracleAccess ps ω with
  | none => 0
  | some rec => ENNReal.ofReal ((rec.usage.bits : ℝ) - lg (1 / pmf (env ξ xs).F rec.X) -
      lg rec.after.M + lg ps.M + 2)
lemma Gstep_eq (w : ℕ) (ε : ℝ) {Ξ : Type} (env : Ξ → List ℕ → CDFOracle) (ξ : Ξ)
    (xs : List ℕ) (ps : PState) (ω : ℕ → Bool) :
    Gstep w ε env ξ xs ps ω = Hs (env ξ xs) ps.M
      (sampleRun w (env ξ xs).toOracleAccess ps.Z ps.M (schedule w ε ps).val.2 ω) := by
  unfold Gstep
  cases h : iteration w ε (env ξ xs).toOracleAccess ps ω with
  | none =>
    dsimp only [iteration] at h
    split at h
    · rename_i hs; simp [Hs, hs]
    · simp at h
  | some rec =>
    obtain ⟨out, hs, hX, hb, ha⟩ := iteration_after w ε _ ps ω rec h
    simp only [Hs, hs, hX, hb, ha]
lemma Gstep_meas (w : ℕ) (ε : ℝ) {Ξ : Type} (env : Ξ → List ℕ → CDFOracle) (ξ : Ξ)
    (xs : List ℕ) (ps : PState) : Measurable (Gstep w ε env ξ xs ps) :=
  iteration_meas w ε (env ξ xs).toOracleAccess ps (fun o => match o with
    | none => 0
    | some rec => ENNReal.ofReal ((rec.usage.bits : ℝ) - lg (1 / pmf (env ξ xs).F rec.X) -
      lg rec.after.M + lg ps.M + 2))
lemma lg_nat_nonneg (k : ℕ) : 0 ≤ lg (k:ℝ) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp [lg]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
lemma sched_lemma (w : ℕ) (ε : ℝ) {Ξ : Type} (env : Ξ → List ℕ → CDFOracle) (ξ : Ξ)
    (hv : ∀ h, (env ξ h).Valid) (n : ℕ) :
    ∀ z m, (schedule w ε ⟨tSched ε n, deltaSched ε n, z, m⟩).val.2 = deltaSched ε (n+1) := by
  obtain ⟨c1, hnone, -⟩ := Aux.online_law w ε (env ξ) hv (n+1)
  have hex : ∃ ω, onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω (n+1) ≠ none := by
    by_contra hc
    push Not at hc
    have : {ω | onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω (n+1) = none} = Set.univ :=
      Set.eq_univ_of_forall hc
    rw [this, measure_univ] at hnone
    exact one_ne_zero hnone
  obtain ⟨ω0, hω0⟩ := hex
  obtain ⟨st', hst'⟩ := Option.ne_none_iff_exists'.1 hω0
  have p2 := Aux.online_pointwise w ε (env ξ) hv ω0 (n+1) st' hst'
  obtain ⟨st, rec, hst, hrec, rfl⟩ := run_succ w ε _ ω0 n st' hst'
  obtain ⟨out0, -, -, -, hafter⟩ := iteration_after w ε _ st.ps _ rec hrec
  have p1 := Aux.online_pointwise w ε (env ξ) hv ω0 n st hst
  intro z m
  have e : schedule w ε ⟨tSched ε n, deltaSched ε n, z, m⟩ = schedule w ε st.ps := by
    rw [← p1.1, ← p1.2.1]; rfl
  rw [e]
  have h2 := p2.2.1
  dsimp only at h2
  rw [hafter] at h2
  exact h2
lemma step_facts (w : ℕ) (ε : ℝ) {Ξ : Type} (env : Ξ → List ℕ → CDFOracle) (ξ : Ξ)
    (hv : ∀ h, (env ξ h).Valid) (n : ℕ) (ω : ℕ → Bool) (st' : OnlineState)
    (h : onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω (n+1) = some st') :
    ∃ st, onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n = some st ∧
      ∃ d : ℝ, 0 ≤ d ∧ Wr env ξ (n+1) st' = Wr env ξ n st + d ∧
        Gstep w ε env ξ (st.recs.map (·.X)) st.ps (fun j => ω (st.pos + j)) = ENNReal.ofReal d := by
  obtain ⟨st, rec, hst, hrec, rfl⟩ := run_succ w ε _ ω n st' h
  refine ⟨st, hst, (rec.usage.bits : ℝ) - lg (1 / pmf (env ξ (st.recs.map (·.X))).F rec.X) -
    lg rec.after.M + lg st.ps.M + 2, ?_, ?_, ?_⟩
  · obtain ⟨out, hs, hX, hb, ha⟩ := iteration_after w ε _ st.ps _ rec hrec
    have p1 := Aux.online_pointwise w ε (env ξ) hv ω n st hst
    have hps : st.ps = ⟨tSched ε n, deltaSched ε n, st.ps.Z, st.ps.M⟩ := by
      rw [← p1.1, ← p1.2.1]
    have hΔ' : (schedule w ε st.ps).val.2 = deltaSched ε (n+1) := by
      rw [hps]; exact sched_lemma w ε env ξ hv n _ _
    rw [hΔ'] at hs
    have hM1 : 1 ≤ st.ps.M := by have := p1.2.2.1; omega
    have := step_nonneg w (env ξ (st.recs.map (·.X))) (hv _) st.ps.Z st.ps.M (deltaSched ε (n+1))
      hM1 p1.2.2.2.1 (delta_ge ε (n+1) (by omega)) p1.2.2.1 _ out hs
    rw [hX, hb, ha]; exact this
  · unfold Wr
    dsimp only
    rw [List.map_append, List.map_cons, List.map_nil, surprisal_snoc]
    push_cast; ring
  · unfold Gstep; rw [hrec]
lemma claim (w : ℕ) (ε : ℝ) {Ξ : Type} (env : Ξ → List ℕ → CDFOracle) (ξ : Ξ)
    (hv : ∀ h, (env ξ h).Valid) (n : ℕ) :
    (∀ ω st, onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n = some st →
      0 ≤ Wr env ξ n st) ∧
    ∫⁻ ω, Wfun w ε env ξ n ω ∂coinMeasure ≤
      ENNReal.ofReal (∑ i ∈ Finset.Icc 1 n, (48 * (lg (deltaSched ε i) / deltaSched ε i) + 2)) := by
  induction n with
  | zero =>
    have h0 : ∀ ω, onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω 0 =
        some ⟨PState.init, 0, []⟩ := fun ω => rfl
    refine ⟨fun ω st h => ?_, ?_⟩
    · rw [h0] at h; cases h; simp [Wr, surprisal, PState.init, lg]
    · simp [Wfun, h0, Wr, surprisal, PState.init, lg]
  | succ n ih =>
    obtain ⟨ihpos, ihint⟩ := ih
    refine ⟨fun ω st' h => ?_, ?_⟩
    · obtain ⟨st, hst, d, hd, hW, -⟩ := step_facts w ε env ξ hv n ω st' h
      rw [hW]; have := ihpos ω st hst; linarith
    · have hpt : ∀ ω, Wfun w ε env ξ (n+1) ω ≤ Wfun w ε env ξ n ω +
          (match onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n with
            | none => 0
            | some st => Gstep w ε env ξ (st.recs.map (·.X)) st.ps (fun j => ω (st.pos + j))) := by
        intro ω
        cases h : onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω (n+1) with
        | none => simp only [Wfun, h]; exact bot_le
        | some st' =>
          obtain ⟨st, hst, d, hd, hW, hG⟩ := step_facts w ε env ξ hv n ω st' h
          simp only [Wfun, h, hst, hG]
          rw [hW]; exact ENNReal.ofReal_add_le
      obtain ⟨c, hnone, hsupp, hsum, hG⟩ := Aux.online_law w ε (env ξ) hv n
      have hWm : Measurable (Wfun w ε env ξ n) := online_meas_fixed w ε (env ξ) hv n
        (fun o => match o with | none => 0 | some st => ENNReal.ofReal (Wr env ξ n st))
      have hGint := hG (Gstep w ε env ξ) (fun xs ps => Gstep_meas w ε env ξ xs ps)
      have hone := hG (fun _ _ _ => 1) (fun _ _ => measurable_const)
      have hsched := sched_lemma w ε env ξ hv n
      set K := 48 * (lg (deltaSched ε (n+1)) / deltaSched ε (n+1)) + 2 with hK
      have hKnn : 0 ≤ K := by have := lg_nat_nonneg (deltaSched ε (n+1)); positivity
      have hterm : ∀ xs m, c xs m * ∫⁻ p, Gstep w ε env ξ xs ⟨tSched ε n, deltaSched ε n, p.1, m⟩ p.2
          ∂(stepMeasure m) ≤ ENNReal.ofReal K * (c xs m * ∫⁻ _, (1:ℝ≥0∞) ∂(stepMeasure m)) := by
        intro xs m
        by_cases hc : c xs m = 0
        · simp [hc]
        · obtain ⟨-, hm1, hmΔ⟩ := hsupp xs m hc
          have heq : ∀ p : ℕ × (ℕ → Bool),
              Gstep w ε env ξ xs ⟨tSched ε n, deltaSched ε n, p.1, m⟩ p.2 =
                Hs (env ξ xs) m (sampleOn w (env ξ xs).toOracleAccess m (deltaSched ε (n+1)) p) := by
            intro p
            rw [Gstep_eq]
            show Hs (env ξ xs) m (sampleRun w _ p.1 m
              (schedule w ε ⟨tSched ε n, deltaSched ε n, p.1, m⟩).val.2 p.2) = _
            rw [hsched]; rfl
          simp_rw [heq]
          rw [lintegral_const, stepMeasure_univ m hm1, mul_one, mul_one, mul_comm (ENNReal.ofReal K) (c xs m)]
          gcongr
          exact step_bound w (env ξ xs) (hv xs) m (deltaSched ε (n+1)) hm1 hmΔ
            (delta_ge ε (n+1) (by omega))
      have hmass : ∫⁻ ω, (match onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n with
            | none => (0:ℝ≥0∞)
            | some _ => 1) ∂coinMeasure ≤ 1 := by
        calc _ ≤ ∫⁻ _, (1:ℝ≥0∞) ∂coinMeasure := lintegral_mono (fun ω => by split <;> simp)
          _ = 1 := by simp
      have hGle : ∫⁻ ω, (match onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n with
            | none => 0
            | some st => Gstep w ε env ξ (st.recs.map (·.X)) st.ps (fun j => ω (st.pos + j)))
            ∂coinMeasure ≤ ENNReal.ofReal K := by
        refine le_trans (le_of_eq hGint) ?_
        calc _ ≤ ∑' xs, ∑' m, ENNReal.ofReal K * (c xs m * ∫⁻ _, (1:ℝ≥0∞) ∂(stepMeasure m)) :=
              ENNReal.tsum_le_tsum (fun xs => ENNReal.tsum_le_tsum (fun m => hterm xs m))
          _ = ENNReal.ofReal K * ∑' xs, ∑' m, c xs m * ∫⁻ _, (1:ℝ≥0∞) ∂(stepMeasure m) := by
              simp_rw [ENNReal.tsum_mul_left]
          _ ≤ ENNReal.ofReal K * 1 := by
              gcongr
              exact le_trans (le_of_eq hone.symm) hmass
          _ = _ := mul_one _
      have hSnn : 0 ≤ ∑ i ∈ Finset.Icc 1 n, (48 * (lg (deltaSched ε i) / deltaSched ε i) + 2) :=
        Finset.sum_nonneg (fun i _ => by have := lg_nat_nonneg (deltaSched ε i); positivity)
      calc ∫⁻ ω, Wfun w ε env ξ (n+1) ω ∂coinMeasure
          ≤ ∫⁻ ω, (Wfun w ε env ξ n ω +
            (match onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n with
            | none => 0
            | some st => Gstep w ε env ξ (st.recs.map (·.X)) st.ps (fun j => ω (st.pos + j))))
            ∂coinMeasure := lintegral_mono hpt
        _ = ∫⁻ ω, Wfun w ε env ξ n ω ∂coinMeasure +
            ∫⁻ ω, (match onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n with
            | none => 0
            | some st => Gstep w ε env ξ (st.recs.map (·.X)) st.ps (fun j => ω (st.pos + j)))
            ∂coinMeasure := lintegral_add_left hWm _
        _ ≤ ENNReal.ofReal (∑ i ∈ Finset.Icc 1 n, (48 * (lg (deltaSched ε i) / deltaSched ε i) + 2))
            + ENNReal.ofReal K := add_le_add ihint hGle
        _ = _ := by
            rw [← ENNReal.ofReal_add hSnn hKnn, Finset.sum_Icc_succ_top (by omega)]
lemma surp_meas {Ξ : Type} [MeasurableSpace Ξ] (env : Ξ → List ℕ → CDFOracle)
    (henv : AdmissibleEnv env) (xs : List ℕ) : Measurable (fun ξ => surprisal env ξ xs) := by
  unfold surprisal
  apply Finset.measurable_sum
  intro i _
  have hp : Measurable (fun ξ => pmf (env ξ (xs.take i)).F (xs.getD i 0)) := by
    unfold pmf cdfPrev
    by_cases hx : xs.getD i 0 = 0
    · simp only [hx, if_true]
      exact (henv.meas_F _ _).sub measurable_const
    · simp only [hx, if_false]
      exact (henv.meas_F _ _).sub (henv.meas_F _ _)
  unfold lg Real.logb
  exact ((measurable_const.div hp).log).div_const _
noncomputable def Psi {Ξ : Type} (env : Ξ → List ℕ → CDFOracle) (n : ℕ) (ξ : Ξ)
    (o : Option OnlineState) : ℝ≥0∞ :=
  match o with
  | none => 0
  | some st => ENNReal.ofReal (Wr env ξ n st)
lemma Wfun_eq (w : ℕ) (ε : ℝ) {Ξ : Type} (env : Ξ → List ℕ → CDFOracle) (ξ : Ξ) (n : ℕ)
    (ω : ℕ → Bool) :
    Wfun w ε env ξ n ω = Psi env n ξ (onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n) := by
  unfold Wfun Psi
  cases onlineRun w ε (fun h => (env ξ h).toOracleAccess) ω n <;> rfl
lemma Psi_meas {Ξ : Type} [MeasurableSpace Ξ] (env : Ξ → List ℕ → CDFOracle)
    (henv : AdmissibleEnv env) (n : ℕ) (o : Option OnlineState) :
    Measurable (fun ξ => Psi env n ξ o) := by
  cases o with
  | none => exact measurable_const
  | some st =>
    unfold Psi Wr
    exact ENNReal.measurable_ofReal.comp
      (((measurable_const.sub (surp_meas env henv _)).sub measurable_const).add measurable_const)
noncomputable def LPsi {Ξ : Type} (env : Ξ → List ℕ → CDFOracle) (ξ : Ξ)
    (o : Option OnlineState) : ℝ :=
  match o with
  | none => 0
  | some st => (st.pos : ℝ) - surprisal env ξ (st.recs.map (·.X))
lemma lossVar_eq (w : ℕ) (ε : ℝ) {Ξ : Type} (env : Ξ → List ℕ → CDFOracle) (n : ℕ)
    (p : Ξ × (ℕ → Bool)) :
    lossVar w ε env n p = LPsi env p.1 (onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n) := by
  unfold lossVar LPsi
  cases onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n <;> rfl
lemma LPsi_meas {Ξ : Type} [MeasurableSpace Ξ] (env : Ξ → List ℕ → CDFOracle)
    (henv : AdmissibleEnv env) (o : Option OnlineState) :
    Measurable (fun ξ => LPsi env ξ o) := by
  cases o with
  | none => exact measurable_const
  | some st => exact measurable_const.sub (surp_meas env henv _)
end F14P61
open F14P61 in
theorem solution (w : ℕ) {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (env : Ξ → List ℕ → CDFOracle) (henv : AdmissibleEnv env) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    Integrable (lossVar w ε env n) (onlineMeasure μ) ∧
      entropyLoss w μ ε env n ≤
        lg (deltaSched ε n) + 48 * ∑ i ∈ Finset.Icc 1 n, lg (deltaSched ε i) / deltaSched ε i := by
  have hv := henv.valid
  have : IsProbabilityMeasure (onlineMeasure μ) := by unfold onlineMeasure; infer_instance
  set S := ∑ i ∈ Finset.Icc 1 n, (48 * (lg (deltaSched ε i) / deltaSched ε i) + 2) with hS
  have hSeq : S = 48 * ∑ i ∈ Finset.Icc 1 n, lg (deltaSched ε i) / deltaSched ε i + 2 * n := by
    rw [hS, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const, Nat.card_Icc]
    ring
  have hSnn : 0 ≤ S :=
    Finset.sum_nonneg (fun i _ => by have := lg_nat_nonneg (deltaSched ε i); positivity)
  set c0 := lg (deltaSched ε n) with hc0
  have hc0nn : 0 ≤ c0 := lg_nat_nonneg _
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  set F : Ξ × (ℕ → Bool) → ℝ≥0∞ := fun p =>
    Psi env n p.1 (onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n) with hF
  have hFm : Measurable F := Aux.online_measurable w ε env henv n (Psi env n) (Psi_meas env henv n)
  have hFint : ∫⁻ p, F p ∂(onlineMeasure μ) ≤ ENNReal.ofReal S := by
    unfold onlineMeasure
    rw [lintegral_prod _ hFm.aemeasurable]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal S ∂μ := by
          refine lintegral_mono (fun ξ => ?_)
          have := (claim w ε env ξ (hv ξ) n).2
          simp only [Wfun_eq] at this
          exact this
      _ = _ := by simp
  have hFfin : ∫⁻ p, F p ∂(onlineMeasure μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFint
  have hFI : Integrable (fun p => (F p).toReal) (onlineMeasure μ) :=
    integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hFfin
  have hLm : Measurable (lossVar w ε env n) := by
    have := Aux.online_measurable w ε env henv n (LPsi env) (LPsi_meas env henv)
    have e : lossVar w ε env n = fun p : Ξ × (ℕ → Bool) =>
        LPsi env p.1 (onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n) :=
      funext (lossVar_eq w ε env n)
    rw [e]; exact this
  have key : ∀ p : Ξ × (ℕ → Bool), ∀ st,
      onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n = some st →
      lossVar w ε env n p = (F p).toReal - 2 * n + lg st.ps.M ∧ 0 ≤ lg st.ps.M ∧
        lg st.ps.M ≤ c0 ∧ 0 ≤ (F p).toReal := by
    intro p st h
    have hW := (claim w ε env p.1 (hv p.1) n).1 p.2 st h
    have pw := Aux.online_pointwise w ε (env p.1) (hv p.1) p.2 n st h
    have hM1 : 1 ≤ st.ps.M := by have := pw.2.2.1; omega
    have hMΔ := pw.2.2.2.2.1 hn
    have hFp : F p = ENNReal.ofReal (Wr env p.1 n st) := by
      simp only [hF, h, Psi]
    rw [hFp, ENNReal.toReal_ofReal hW, lossVar_eq, h]
    refine ⟨?_, lg_nat_nonneg _, ?_, hW⟩
    · simp only [LPsi, Wr]; ring
    · rw [hc0]; unfold lg
      exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (show 0 < st.ps.M by omega))
        (by exact_mod_cast hMΔ)
  have hFfin' : ∀ p, F p < ⊤ := by
    intro p
    simp only [hF, Psi]
    split <;> simp
  have hInt : Integrable (lossVar w ε env n) (onlineMeasure μ) := by
    refine Integrable.mono' (hFI.add (integrable_const (2 * (n:ℝ) + c0))) hLm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => ?_))
    have hF0 : 0 ≤ (F p).toReal := ENNReal.toReal_nonneg
    cases hr : onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n with
    | none =>
      rw [lossVar_eq, hr]
      simp only [LPsi, norm_zero, Pi.add_apply]
      linarith
    | some st =>
      obtain ⟨hL, h1, h2, h3⟩ := key p st hr
      rw [Real.norm_eq_abs, abs_le, hL]
      simp only [Pi.add_apply]
      constructor <;> linarith
  have hnull : ∀ᵐ p ∂(onlineMeasure μ),
      onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n ≠ none := by
    have hsm : MeasurableSet {p : Ξ × (ℕ → Bool) |
        onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n = none} := by
      have := Aux.online_measurable w ε env henv n (β := Bool) (fun _ o => o.isNone)
        (fun _ => measurable_const)
      have h2 := this (measurableSet_singleton true)
      convert h2 using 1
      ext p
      simp [Option.isNone_iff_eq_none]
    rw [ae_iff]
    simp only [ne_eq, not_not]
    unfold onlineMeasure
    rw [Measure.prod_apply hsm]
    have h0 : ∀ ξ, coinMeasure (Prod.mk ξ ⁻¹' {p : Ξ × (ℕ → Bool) |
        onlineRun w ε (fun h => (env p.1 h).toOracleAccess) p.2 n = none}) = 0 := by
      intro ξ
      obtain ⟨c, hnone, -⟩ := Aux.online_law w ε (env ξ) (hv ξ) n
      exact hnone
    rw [lintegral_congr (fun ξ => h0 ξ)]
    simp
  have hle : lossVar w ε env n ≤ᵐ[onlineMeasure μ] fun p => (F p).toReal + (c0 - 2 * n) := by
    filter_upwards [hnull] with p hp
    obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.1 hp
    obtain ⟨hL, h1, h2, h3⟩ := key p st hst
    rw [hL]; linarith
  refine ⟨hInt, ?_⟩
  unfold entropyLoss
  calc ∫ p, lossVar w ε env n p ∂onlineMeasure μ
      ≤ ∫ p, ((F p).toReal + (c0 - 2 * n)) ∂onlineMeasure μ :=
        integral_mono_ae hInt (hFI.add (integrable_const _)) hle
    _ = (∫⁻ p, F p ∂onlineMeasure μ).toReal + (c0 - 2 * n) := by
        rw [integral_add hFI (integrable_const _), integral_const,
          integral_toReal hFm.aemeasurable (Filter.Eventually.of_forall hFfin')]
        simp
    _ ≤ S + (c0 - 2 * n) := by
        gcongr
        exact ENNReal.toReal_le_of_le_ofReal hSnn hFint
    _ = _ := by rw [hSeq]; ring
