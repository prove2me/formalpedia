-- Prove2me | solution 1 for IntroDelayAMDP.lemma_A_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:17:46.47639+00:00
-- url     : https://prove2.me/submissions/acbd2166-07d6-4ece-82eb-992cecc3f519

import Mathlib
import Theorems.hex_0b.hex_24.Thm_IntroDelayAMDP_Infra_tape_measurability
import Theorems.hex_67.hex_7b.Thm_IntroDelayAMDP_Infra_traj_condExp
import Theorems.hex_41.hex_29.Thm_IntroDelayAMDP_Infra_trajProb_sums
import Theorems.hex_01.hex_a5.Thm_IntroDelayAMDP_Infra_run_invariants
import Definitions.hex_4a.hex_7e.Def_IntroDelayAMDP_tabParams
import Definitions.hex_88.hex_df.Def_IntroDelayAMDP_IsPolicy
import Definitions.hex_43.hex_d2.Def_IntroDelayAMDP_occS
import Definitions.hex_c8.hex_81.Def_IntroDelayAMDP_qFun
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_f0.hex_85.Def_IntroDelayAMDP_occ
import Definitions.hex_16.hex_9e.Def_IntroDelayAMDP_expPolicy
import Definitions.hex_2b.hex_5d.Def_IntroDelayAMDP_lossToGo
import Definitions.hex_56.hex_ee.Def_IntroDelayAMDP_goodEvent
import Definitions.hex_79.hex_8c.Def_IntroDelayAMDP_alg1QLow
import Definitions.hex_75.hex_59.Def_IntroDelayAMDP_alg1Unfinished
import Definitions.hex_ca.hex_a0.Def_IntroDelayAMDP_tapeMeasure
import Definitions.hex_9a.hex_c5.Def_IntroDelayAMDP_bonus1
import Definitions.hex_01.hex_26.Def_IntroDelayAMDP_bonus2
import Definitions.hex_0c.hex_a2.Def_IntroDelayAMDP_eventA7
import Definitions.hex_f7.hex_c1.Def_IntroDelayAMDP_bias1
import Definitions.hex_8c.hex_c3.Def_IntroDelayAMDP_alg1QHat
import Definitions.hex_0c.hex_bc.Def_IntroDelayAMDP_alg1WHat
import Theorems.hex_d0.hex_53.Thm_IntroDelayAMDP_Aux_A9_attempt_conc
import Theorems.hex_6e.hex_d3.Thm_IntroDelayAMDP_lemma_D_1
import Theorems.hex_1d.hex_e7.Thm_IntroDelayAMDP_lemma_D_2

namespace IntroDelayAMDP.A9P

open MeasureTheory IntroDelayAMDP

/-! ## Measurability helpers -/

theorem meas_factor {Ω D β : Type*} [MeasurableSpace Ω] [Countable D] [MeasurableSpace β]
    (d : Ω → D) (hd : ∀ x, MeasurableSet {ω | d ω = x}) (g : D → β) :
    Measurable (fun ω => g (d ω)) := by
  intro S _
  have : (fun ω => g (d ω)) ⁻¹' S = ⋃ x ∈ (g ⁻¹' S), {ω | d ω = x} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun x _ => hd x)

section run
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams)

include hP in
theorem runState_meas (κ : ℕ) {β : Type*} [MeasurableSpace β] (g : AlgState St A → β) :
    Measurable[tapeFilt St A K H κ] (fun ω => g (runState L P ℓ p ω κ)) := by
  obtain ⟨D, hD, d, Φ, hd, hΦ⟩ := (Infra.tape_measurability (K := K) L P hP ℓ p).2.2.1 κ
  have : (fun ω => g (runState L P ℓ p ω κ)) = fun ω => (g ∘ Φ) (d ω) := by
    funext ω; simp [hΦ ω]
  rw [this]
  exact @meas_factor _ _ _ (tapeFilt St A K H κ) hD _ d hd _

include hP in
theorem runState_measSet (κ : ℕ) (Q : AlgState St A → Prop) :
    MeasurableSet[tapeFilt St A K H κ] {ω | Q (runState L P ℓ p ω κ)} := by
  classical
  have h := runState_meas (K := K) L P hP ℓ p κ (β := Prop) (fun σ => Q σ)
  have : {ω : Tape St A K H | Q (runState L P ℓ p ω κ)} =
      (fun ω : Tape St A K H => Q (runState L P ℓ p ω κ)) ⁻¹' {True} := by
    ext ω; simp
  rw [this]
  exact h (measurableSet_singleton _)

include hP ℓ p in
theorem filt_le (κ : ℕ) : tapeFilt St A K H κ ≤ (inferInstance : MeasurableSpace (Tape St A K H)) :=
  (Infra.tape_measurability (K := K) L P hP ℓ p).1 κ

include hP ℓ p in
theorem filt_mono {κ κ' : ℕ} (h : κ ≤ κ') : tapeFilt St A K H κ ≤ tapeFilt St A K H κ' :=
  (Infra.tape_measurability (K := K) L P hP ℓ p).2.1 κ κ' h

/-- the tape filtration -/
noncomputable def filt (hP : IsTransition L P) : Filtration ℕ (inferInstance : MeasurableSpace (Tape St A K H)) where
  seq := tapeFilt St A K H
  mono' := fun _ _ h => filt_mono L P hP ℓ p h
  le' := fun κ => filt_le L P hP ℓ p κ

theorem filt_apply (κ : ℕ) : (filt (K := K) L P ℓ p hP) κ = tapeFilt St A K H κ := rfl

include hP in
/-- the trajectory prefix of episode `k` is `𝓕_{k+1}`-measurable (fibres) -/
theorem traj_fiber (k m : ℕ) (t : Fin (m + 1) → St × A) :
    MeasurableSet[tapeFilt St A K H (k + 1)]
      {ω | (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i) = t} := by
  have : {ω | (fun i : Fin (m + 1) => alg1Traj (K := K) L P ℓ p ω k i) = t} =
      ⋂ i : Fin (m + 1), {ω | alg1Traj L P ℓ p ω k i = t i} := by
    ext ω; simp [funext_iff]
  rw [this]
  exact MeasurableSet.iInter (fun i =>
    (Infra.tape_measurability (K := K) L P hP ℓ p).2.2.2.1 k i (t i))

include hP in
theorem eval_traj_meas (k m : ℕ) (F : Tape St A K H → (Fin (m + 1) → St × A) → ℝ)
    (hF : ∀ t, Measurable[tapeFilt St A K H k] (F · t)) :
    Measurable[tapeFilt St A K H (k + 1)]
      (fun ω => F ω (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i)) := by
  classical
  have : (fun ω => F ω (fun i : Fin (m + 1) => alg1Traj (K := K) L P ℓ p ω k i)) =
      fun ω => ∑ t, ({ω | (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i) = t}.indicator
        (fun ω => F ω t) ω) := by
    funext ω
    rw [Finset.sum_eq_single (fun i : Fin (m + 1) => alg1Traj L P ℓ p ω k i)]
    · simp
    · intro b _ hb; simp [Set.indicator, Ne.symm hb]
    · simp
  rw [this]
  refine Finset.measurable_sum _ (fun t _ => ?_)
  refine Measurable.indicator ?_ (traj_fiber L P hP ℓ p k m t)
  exact (hF t).mono (filt_mono L P hP ℓ p (Nat.le_succ k)) le_rfl

end run

end IntroDelayAMDP.A9P


namespace IntroDelayAMDP.A9P

open IntroDelayAMDP

/-! ## Parameter facts -/

structure ParamFacts (C : ℝ) (S A H K : ℕ) (δ : ℝ) : Prop where
  iota_ge : 1 ≤ (tabParams C 0 S A H K δ).iota
  nu_eq : (tabParams C 0 S A H K δ).nu = 10 * (tabParams C 0 S A H K δ).iota ^ 2
  nu_ge : 10 ≤ (tabParams C 0 S A H K δ).nu
  eta_pos : 0 < (tabParams C 0 S A H K δ).eta
  eta_le : (tabParams C 0 S A H K δ).eta ≤
    1 / (C ^ 3 * (H : ℝ) ^ 2 * ((tabParams C 0 S A H K δ).nu + H) * (tabParams C 0 S A H K δ).iota)
  gamma_eq : (tabParams C 0 S A H K δ).gamma = (tabParams C 0 S A H K δ).eta * (H : ℝ) ^ 2
  gamma_pos : 0 < (tabParams C 0 S A H K δ).gamma
  gamma_le : (tabParams C 0 S A H K δ).gamma ≤ 1
  theta_eq : (tabParams C 0 S A H K δ).theta = C ^ 2 * (tabParams C 0 S A H K δ).eta * (H : ℝ) ^ 2 *
    ((tabParams C 0 S A H K δ).nu + H) * (tabParams C 0 S A H K δ).iota
  theta_pos : 0 < (tabParams C 0 S A H K δ).theta
  M_ge : 1 ≤ (tabParams C 0 S A H K δ).M
  M_le : ((tabParams C 0 S A H K δ).M : ℝ) ≤ 4 * (tabParams C 0 S A H K δ).iota /
    (tabParams C 0 S A H K δ).theta + 1
  c1_eq : (tabParams C 0 S A H K δ).c1 = C * (tabParams C 0 S A H K δ).nu
  log_le : Real.log (32 / δ) ≤ (tabParams C 0 S A H K δ).iota

theorem log32_aux (C δ X : ℝ) (hC : 40 ≤ C) (hδ : 0 < δ) (hδ1 : δ < 1) (hX : C / δ ≤ X) :
    Real.log (32 / δ) ≤ 2 * Real.log X := by
  have hCδ : 32 / δ ≤ C / δ := by gcongr; linarith
  have hX1 : 1 ≤ X := by
    have : 1 ≤ C / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    linarith
  have hXX : X ≤ X ^ 2 := le_self_pow₀ hX1 (by norm_num)
  have h32 : Real.log (32 / δ) ≤ Real.log (X ^ 2) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_pow] at h32
  push_cast at h32
  linarith

theorem paramFacts (C : ℝ) (hC : 40 ≤ C) (S A H K : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H)
    (hK : 1 ≤ K) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) : ParamFacts C S A H K δ := by
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hC0 : 0 < C := by linarith
  set X : ℝ := C * S * A * H * K / δ with hX
  have hSAHK : (1 : ℝ) ≤ S * A * H * K := by
    have := mul_le_mul hS' hA' zero_le_one (by linarith)
    have := mul_le_mul this hH' zero_le_one (by positivity)
    have := mul_le_mul this hK' zero_le_one (by positivity)
    simpa using this
  have hXC : C ≤ X := by
    rw [hX, le_div_iff₀ hδ]
    calc C * δ ≤ C * 1 := by gcongr
      _ = C * 1 := rfl
      _ ≤ C * (S * A * H * K) := by gcongr
      _ = C * S * A * H * K := by ring
  have hlogC : 3 ≤ Real.log C := by
    have : Real.exp 3 ≤ C := by
      have : Real.exp 3 < 21 := by
        have := Real.exp_one_lt_d9
        have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        have h4 : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ this (Real.exp_pos 1).le (by norm_num)
        norm_num at h4; linarith
      linarith
    rw [← Real.log_exp 3]
    exact Real.log_le_log (Real.exp_pos 3) this
  have hlogX : Real.log C ≤ Real.log X := Real.log_le_log hC0 hXC
  set ι := (tabParams C 0 S A H K δ).iota with hι
  have hιdef : ι = 2 * Real.log X := by rw [hι, hX]; rfl
  have hι1 : 1 ≤ ι := by rw [hιdef]; linarith
  have hι0 : 0 < ι := by linarith
  set ν := (tabParams C 0 S A H K δ).nu with hν
  have hνdef : ν = 10 * ι ^ 2 := rfl
  have hν10 : 10 ≤ ν := by rw [hνdef]; nlinarith
  set η := (tabParams C 0 S A H K δ).eta with hη
  have hηdef : η = min (1 / (C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * (ι + ((0 : ℕ) : ℝ))))
      (Real.sqrt ((H * Real.log A + ι ^ 3) / ((H : ℝ) ^ 3 * (ν + H) * ι * S * A * K))) := rfl
  have hden : 0 < C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * ι := by positivity
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA'
  have hη0 : 0 < η := by
    rw [hηdef]
    apply lt_min
    · simp only [Nat.cast_zero, add_zero]; positivity
    · apply Real.sqrt_pos.2
      apply div_pos
      · have : 0 < ι ^ 3 := by positivity
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ H) hlogA]
      · positivity
  have hηle : η ≤ 1 / (C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * ι) := by
    rw [hηdef]; simp only [Nat.cast_zero, add_zero]; exact min_le_left _ _
  have hγ : (tabParams C 0 S A H K δ).gamma = η * (H : ℝ) ^ 2 := rfl
  have hθ : (tabParams C 0 S A H K δ).theta = C ^ 2 * η * (H : ℝ) ^ 2 * (ν + H) * ι := rfl
  have hθ0 : 0 < (tabParams C 0 S A H K δ).theta := by rw [hθ]; positivity
  have hM : (tabParams C 0 S A H K δ).M = Nat.ceil (4 * ι / (tabParams C 0 S A H K δ).theta) := rfl
  refine ⟨hι1, hνdef, hν10, hη0, hηle, hγ, by rw [hγ]; positivity, ?_, hθ, hθ0, ?_, ?_, rfl, ?_⟩
  · -- γ ≤ 1
    rw [hγ]
    have h1 : η * (H : ℝ) ^ 2 ≤ 1 / (C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * ι) * (H : ℝ) ^ 2 := by
      gcongr
    refine le_trans h1 ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_one hden]
    have : (H : ℝ) ^ 2 * 1 ≤ C ^ 3 * (H : ℝ) ^ 2 * (ν + H) * ι := by
      have h3 : 1 ≤ C ^ 3 * (ν + H) * ι := by
        have : 1 ≤ C ^ 3 := one_le_pow₀ (by linarith)
        have h4 : 1 ≤ (ν + H) * ι := by nlinarith
        nlinarith
      nlinarith [sq_nonneg (H : ℝ)]
    linarith
  · rw [hM]; exact Nat.one_le_iff_ne_zero.2 (by
      intro h0; rw [Nat.ceil_eq_zero] at h0
      have : 0 < 4 * ι / (tabParams C 0 S A H K δ).theta := by positivity
      linarith)
  · rw [hM]; exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
  · show Real.log (32 / δ) ≤ ι
    rw [hιdef]
    have hCd : C / δ ≤ X := by
      rw [hX]
      apply div_le_div_of_nonneg_right _ hδ.le
      calc C = C * 1 * 1 * 1 * 1 := by ring
        _ ≤ C * S * A * H * K := by gcongr
    exact log32_aux C δ X hC hδ hδ1 hCd

end IntroDelayAMDP.A9P


namespace IntroDelayAMDP.A9P

open IntroDelayAMDP

/-! ## Deterministic facts -/

theorem expPolicy_pos {St A : Type} [Fintype A] [Nonempty A] (η : ℝ) (G : St → A → ℝ) (s : St) (a : A) :
    0 < expPolicy η G s a := by
  unfold expPolicy
  apply div_pos (Real.exp_pos _)
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem expPolicy_isPolicy {St A : Type} [Fintype A] [Nonempty A] (η : ℝ) (G : St → A → ℝ) :
    IsPolicy (expPolicy η G) := by
  intro s
  refine ⟨fun a => (expPolicy_pos η G s a).le, ?_⟩
  unfold expPolicy
  rw [← Finset.sum_div, div_self]
  exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'

theorem policy_le_one {St A : Type} [Fintype A] {π : St → A → ℝ} (hπ : IsPolicy π) (s : St) (a : A) :
    π s a ≤ 1 := by
  rw [← (hπ s).2]
  exact Finset.single_le_sum (fun b _ => (hπ s).1 b) (Finset.mem_univ a)

section
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
  (π : St → A → ℝ) (hπ : IsPolicy π)

omit [DecidableEq St] in
include hP in
theorem row_sum_le (s : St) (a : A) : ∑ s', P s a s' ≤ 1 := by
  by_cases h : L.layer s + 1 < H
  · exact (hP.2.2 s a h).le
  · have : ∀ s', P s a s' = 0 := by
      intro s'
      by_contra hne
      have := hP.2.1 s a s' hne
      have := L.layer_lt s'
      omega
    simp [this]

include hP hπ in
theorem occIter_nonneg (n : ℕ) (s : St) : 0 ≤ occIter P π L.s0 n s := by
  induction n generalizing s with
  | zero => simp only [occIter]; split_ifs <;> norm_num
  | succ n ih =>
    simp only [occIter]
    exact Finset.sum_nonneg (fun s _ => Finset.sum_nonneg (fun a _ =>
      mul_nonneg (mul_nonneg (ih s) ((hπ s).1 a)) (hP.1 s a _)))

include hP hπ in
theorem occIter_sum_le (n : ℕ) : ∑ s, occIter P π L.s0 n s ≤ 1 := by
  induction n with
  | zero => simp [occIter]
  | succ n ih =>
    simp only [occIter]
    rw [Finset.sum_comm]
    calc ∑ s, ∑ s', ∑ a, occIter P π L.s0 n s * π s a * P s a s'
        = ∑ s, occIter P π L.s0 n s * ∑ a, π s a * ∑ s', P s a s' := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s' _ => ?_)
          ring
      _ ≤ ∑ s, occIter P π L.s0 n s * 1 := by
          gcongr with s _
          · exact occIter_nonneg L P hP π hπ n s
          · calc ∑ a, π s a * ∑ s', P s a s' ≤ ∑ a, π s a * 1 := by
                  gcongr with a _
                  · exact (hπ s).1 a
                  · exact row_sum_le L P hP s a
              _ = 1 := by simp [(hπ s).2]
      _ ≤ 1 := by simpa using ih

include hP hπ in
theorem occS_nonneg (s : St) : 0 ≤ occS L P π s := occIter_nonneg L P hP π hπ _ s

include hP hπ in
theorem occS_le_one (s : St) : occS L P π s ≤ 1 := by
  unfold occS
  refine le_trans ?_ (occIter_sum_le L P hP π hπ (L.layer s))
  exact Finset.single_le_sum (f := fun s' => occIter P π L.s0 (L.layer s) s')
    (fun s' _ => occIter_nonneg L P hP π hπ _ s') (Finset.mem_univ s)

include hP hπ in
theorem occS_sum_le : ∑ s, occS L P π s ≤ H := by
  unfold occS
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range H) (g := L.layer)
    (f := fun s => occIter P π L.s0 (L.layer s) s)
    (fun s _ => Finset.mem_range.2 (L.layer_lt s))]
  calc ∑ h ∈ Finset.range H, ∑ s ∈ Finset.univ.filter (fun s => L.layer s = h),
        occIter P π L.s0 (L.layer s) s
      = ∑ h ∈ Finset.range H, ∑ s ∈ Finset.univ.filter (fun s => L.layer s = h),
        occIter P π L.s0 h s := by
        refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun s hs => ?_))
        rw [(Finset.mem_filter.1 hs).2]
    _ ≤ ∑ h ∈ Finset.range H, ∑ s, occIter P π L.s0 h s := by
        refine Finset.sum_le_sum (fun h _ => ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun s _ _ => occIter_nonneg L P hP π hπ h s)
    _ ≤ ∑ h ∈ Finset.range H, (1 : ℝ) := by
        gcongr with h _
        exact occIter_sum_le L P hP π hπ h
    _ = H := by simp

include hP hπ in
theorem occ_nonneg (s : St) (a : A) : 0 ≤ occ L P π s a :=
  mul_nonneg (occS_nonneg L P hP π hπ s) ((hπ s).1 a)

include hP hπ in
theorem occ_le_one (s : St) (a : A) : occ L P π s a ≤ 1 := by
  unfold occ
  have := occS_le_one L P hP π hπ s
  have := policy_le_one hπ s a
  have := occS_nonneg L P hP π hπ s
  have := (hπ s).1 a
  nlinarith

include hP hπ in
theorem valueIter_bounds (c : St → A → ℝ) (hc : ∀ s a, 0 ≤ c s a ∧ c s a ≤ 1) (n : ℕ) (s : St) :
    0 ≤ valueIter P c π n s ∧ valueIter P c π n s ≤ n := by
  induction n generalizing s with
  | zero => simp [valueIter]
  | succ n ih =>
    simp only [valueIter]
    constructor
    · exact Finset.sum_nonneg (fun a _ => mul_nonneg ((hπ s).1 a) (add_nonneg (hc s a).1
        (Finset.sum_nonneg (fun s' _ => mul_nonneg (hP.1 s a s') (ih s').1))))
    · calc ∑ a, π s a * (c s a + ∑ s', P s a s' * valueIter P c π n s')
          ≤ ∑ a, π s a * (1 + n) := by
            gcongr with a _
            · exact (hπ s).1 a
            · exact (hc s a).2
            · calc ∑ s', P s a s' * valueIter P c π n s' ≤ ∑ s', P s a s' * n := by
                    gcongr with s' _
                    · exact hP.1 s a s'
                    · exact (ih s').2
                _ = (∑ s', P s a s') * n := by rw [Finset.sum_mul]
                _ ≤ 1 * n := by gcongr; exact row_sum_le L P hP s a
                _ = n := one_mul _
        _ = ((n + 1 : ℕ) : ℝ) := by rw [← Finset.sum_mul, (hπ s).2]; push_cast; ring

include hP hπ in
theorem qFun_bounds (c : St → A → ℝ) (hc : ∀ s a, 0 ≤ c s a ∧ c s a ≤ 1) (s : St) (a : A) :
    0 ≤ qFun L P c π s a ∧ qFun L P c π s a ≤ H := by
  unfold qFun vFun
  have hH : 1 ≤ H := by have := L.layer_lt s; omega
  constructor
  · exact add_nonneg (hc s a).1 (Finset.sum_nonneg (fun s' _ =>
      mul_nonneg (hP.1 s a s') (valueIter_bounds L P hP π hπ c hc _ s').1))
  · have h1 : ∀ s', P s a s' * valueIter P c π (H - L.layer s') s' ≤ P s a s' * ((H : ℝ) - 1) := by
      intro s'
      by_cases hz : P s a s' = 0
      · simp [hz]
      · have hl := hP.2.1 s a s' hz
        apply mul_le_mul_of_nonneg_left _ (hP.1 s a s')
        refine le_trans (valueIter_bounds L P hP π hπ c hc _ s').2 ?_
        have : H - L.layer s' ≤ H - 1 := by omega
        calc ((H - L.layer s' : ℕ) : ℝ) ≤ ((H - 1 : ℕ) : ℝ) := by exact_mod_cast this
          _ = (H : ℝ) - 1 := by rw [Nat.cast_sub hH]; simp
    calc c s a + ∑ s', P s a s' * valueIter P c π (H - L.layer s') s'
        ≤ 1 + ∑ s', P s a s' * ((H : ℝ) - 1) := by
          have := Finset.sum_le_sum (fun s' (_ : s' ∈ Finset.univ) => h1 s')
          linarith [(hc s a).2]
      _ = 1 + (∑ s', P s a s') * ((H : ℝ) - 1) := by rw [Finset.sum_mul]
      _ ≤ 1 + 1 * ((H : ℝ) - 1) := by
          have : (0 : ℝ) ≤ (H : ℝ) - 1 := by
            have : (1 : ℝ) ≤ H := by exact_mod_cast hH
            linarith
          gcongr
          exact row_sum_le L P hP s a
      _ = H := by ring

end

theorem lossToGo_bounds {St A : Type} (c : St → A → ℝ) (hc : ∀ s a, 0 ≤ c s a ∧ c s a ≤ 1)
    (H : ℕ) (τ : ℕ → St × A) (h : ℕ) :
    0 ≤ lossToGo c H τ h ∧ lossToGo c H τ h ≤ H := by
  unfold lossToGo
  constructor
  · exact Finset.sum_nonneg (fun i _ => (hc _ _).1)
  · calc ∑ h' ∈ Finset.Ico h H, c (τ h').1 (τ h').2 ≤ ∑ h' ∈ Finset.Ico h H, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => (hc _ _).2)
      _ = (Finset.Ico h H).card := by simp
      _ ≤ H := by
          have : (Finset.Ico h H).card ≤ H := by simp
          exact_mod_cast this

end IntroDelayAMDP.A9P


namespace IntroDelayAMDP.A9P

open MeasureTheory IntroDelayAMDP

open Classical

/-! ## Core quantities of the proof of Lemma A.9 -/

section core
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
    (πs : St → A → ℝ)

/-- `p_k(s,a) = γ + (1-γ) q^{π_k}(s,a)/2` -/
noncomputable def prk (k : ℕ) (s : St) (a : A) (ω : Tape St A K H) : ℝ :=
  p.gamma + (1 - p.gamma) * occ L P (alg1Policy L P ℓ p ω k) s a / 2

/-- the start conditions known before episode `k` -/
def okS (k : ℕ) (s : St) (a : A) (ω : Tape St A K H) : Prop :=
  p.theta ≤ alg1QLow L P ℓ p ω k s a ∧ (alg1Unfinished L P ℓ p ω k s a : ℝ) < p.nu

noncomputable def wt (k : ℕ) (s : St) (a : A) (ω : Tape St A K H) : ℝ :=
  if okS L P ℓ p k s a ω then occS L P πs s * alg1Policy L P ℓ p ω k s a / (2 * prk L P ℓ p k s a ω)
  else 0

/-- visit indicator times loss-to-go, on a trajectory of length `m+1` -/
noncomputable def vl (k m : ℕ) (s : St) (a : A) (t : Fin (m + 1) → St × A) : ℝ :=
  if h : L.layer s ≤ m then
    (if t ⟨L.layer s, Nat.lt_succ_of_le h⟩ = (s, a) then
      ∑ i : Fin (m + 1), (if L.layer s ≤ (i : ℕ) then ℓ k (t i).1 (t i).2 else 0) else 0)
  else 0

def early (k : ℕ) : Prop := k + 1 + p.M ≤ K

noncomputable def ie (k : ℕ) (ω : Tape St A K H) : ℝ :=
  if early (K := K) p k ∧ ω ∈ goodEvent K L P ℓ p k then 1 else 0

noncomputable def Fx (k m : ℕ) (ω : Tape St A K H) (t : Fin (m + 1) → St × A) : ℝ :=
  ie L P ℓ p k ω * ∑ s, ∑ a, wt L P ℓ p πs k s a ω * vl L ℓ k m s a t

noncomputable def cY (H : ℕ) (p : AlgParams) : ℝ := (1 + 4 * (p.nu + 1) * H) * p.eta

noncomputable def Fy (k m : ℕ) (ω : Tape St A K H) (t : Fin (m + 1) → St × A) : ℝ :=
  cY H p * ie L P ℓ p k ω * ∑ s, ∑ a, (wt L P ℓ p πs k s a ω * vl L ℓ k m s a t) ^ 2

noncomputable def Vk (k : ℕ) (ω : Tape St A K H) : ℝ :=
  ie L P ℓ p k ω * ∑ s, ∑ a, (if okS L P ℓ p k s a ω then
    occS L P πs s * alg1Policy L P ℓ p ω k s a / occ L P (alg1Policy L P ℓ p ω k) s a else 0)

noncomputable def tr (k m : ℕ) (ω : Tape St A K H) : Fin (m + 1) → St × A :=
  fun i => alg1Traj L P ℓ p ω k i

end core

/-! ### elementary bounds -/

theorem trajProb_nonneg {St A : Type} [DecidableEq St] {H : ℕ} (L : LayeredSpace St H)
    (P : St → A → St → ℝ) (hP0 : ∀ s a s', 0 ≤ P s a s') (π : St → A → ℝ) (hπ : ∀ s a, 0 ≤ π s a)
    {h : ℕ} (t : Fin (h + 1) → St × A) : 0 ≤ trajProb L P π t := by
  unfold trajProb
  refine mul_nonneg (mul_nonneg ?_ (Finset.prod_nonneg (fun i _ => hP0 _ _ _)))
    (Finset.prod_nonneg (fun i _ => hπ _ _))
  split_ifs <;> norm_num

theorem sq_sum_le_of_support {X : Type*} [Fintype X] (S : Finset X) (n : ℕ) (hS : S.card ≤ n)
    (f : X → ℝ) (hf : ∀ x ∉ S, f x = 0) : (∑ x, f x) ^ 2 ≤ n * ∑ x, f x ^ 2 := by
  have h1 : ∑ x, f x = ∑ x ∈ S, f x :=
    (Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hf x hx)).symm
  have h2 : ∑ x ∈ S, f x ^ 2 ≤ ∑ x, f x ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun x _ _ => sq_nonneg _)
  rw [h1]
  calc (∑ x ∈ S, f x) ^ 2 ≤ S.card * ∑ x ∈ S, f x ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ n * ∑ x, f x ^ 2 := by
        gcongr

section core2
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
    (πs : St → A → ℝ)

/-- the set of pairs visited by a trajectory -/
noncomputable def visSet (m : ℕ) (t : Fin (m + 1) → St × A) : Finset (St × A) :=
  Finset.univ.filter (fun x => ∃ h : L.layer x.1 ≤ m, t ⟨L.layer x.1, Nat.lt_succ_of_le h⟩ = x)

theorem visSet_card (m : ℕ) (t : Fin (m + 1) → St × A) : (visSet L m t).card ≤ H := by
  have : (visSet L m t).card ≤ (Finset.range H).card := by
    apply Finset.card_le_card_of_injOn (fun x => L.layer x.1)
    · intro x _; simp [L.layer_lt x.1]
    · intro x hx y hy hxy
      simp only [visSet, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      obtain ⟨h1, e1⟩ := hx
      obtain ⟨h2, e2⟩ := hy
      simp only at hxy
      rw [← e1, ← e2]
      congr 1
      exact Fin.ext hxy
  simpa using this

theorem vl_eq_zero (k m : ℕ) (s : St) (a : A) (t : Fin (m + 1) → St × A)
    (h : (s, a) ∉ visSet L m t) : vl L ℓ k m s a t = 0 := by
  unfold vl
  split_ifs with h1 h2
  · exfalso; apply h
    simp only [visSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h1, h2⟩
  · rfl
  · rfl

theorem vl_bounds (k m : ℕ) (hm : m + 1 = H) (hℓ : ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (s : St) (a : A) (t : Fin (m + 1) → St × A) :
    0 ≤ vl L ℓ k m s a t ∧ vl L ℓ k m s a t ≤ H := by
  unfold vl
  split_ifs with h1 h2
  · constructor
    · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> [exact (hℓ _ _).1; exact le_rfl])
    · calc ∑ i : Fin (m + 1), (if L.layer s ≤ (i : ℕ) then ℓ k (t i).1 (t i).2 else 0)
          ≤ ∑ i : Fin (m + 1), (1 : ℝ) :=
            Finset.sum_le_sum (fun i _ => by split_ifs <;> [exact (hℓ _ _).2; norm_num])
        _ = H := by simp [← hm]
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨le_rfl, by positivity⟩

end core2

end IntroDelayAMDP.A9P


namespace IntroDelayAMDP.A9P

open MeasureTheory IntroDelayAMDP

open Classical

section E
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (πs : St → A → ℝ) (hπs : IsPolicy πs)

theorem ie_cases (k : ℕ) (ω : Tape St A K H) : ie L P ℓ p k ω = 0 ∨ ie L P ℓ p k ω = 1 := by
  unfold ie; split_ifs <;> simp

theorem ie_nonneg (k : ℕ) (ω : Tape St A K H) : 0 ≤ ie L P ℓ p k ω := by
  rcases ie_cases L P ℓ p k ω with h | h <;> rw [h] <;> norm_num

theorem ie_le_one (k : ℕ) (ω : Tape St A K H) : ie L P ℓ p k ω ≤ 1 := by
  rcases ie_cases L P ℓ p k ω with h | h <;> rw [h] <;> norm_num

include hP in
theorem prk_ge (hγ : 0 ≤ p.gamma) (hγ1 : p.gamma ≤ 1) (k : ℕ) (s : St) (a : A)
    (ω : Tape St A K H) :
    p.gamma ≤ prk L P ℓ p k s a ω ∧
      occ L P (alg1Policy L P ℓ p ω k) s a / 2 ≤ prk L P ℓ p k s a ω := by
  have hπ : IsPolicy (alg1Policy L P ℓ p ω k) := expPolicy_isPolicy _ _
  have h0 := occ_nonneg L P hP _ hπ s a
  have h1 := occ_le_one L P hP _ hπ s a
  unfold prk
  constructor
  · have : 0 ≤ (1 - p.gamma) * occ L P (alg1Policy L P ℓ p ω k) s a / 2 := by
      apply div_nonneg (mul_nonneg (by linarith) h0) (by norm_num)
    linarith
  · nlinarith

include hP hπs in
theorem wt_bounds (hγ : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (k : ℕ) (s : St) (a : A)
    (ω : Tape St A K H) :
    0 ≤ wt L P ℓ p πs k s a ω ∧
    (okS L P ℓ p k s a ω → 0 < occ L P (alg1Policy L P ℓ p ω k) s a →
      wt L P ℓ p πs k s a ω ≤
        occS L P πs s * alg1Policy L P ℓ p ω k s a / occ L P (alg1Policy L P ℓ p ω k) s a) := by
  have hπ : IsPolicy (alg1Policy L P ℓ p ω k) := expPolicy_isPolicy _ _
  have hpr := prk_ge L P hP ℓ p hγ.le hγ1 k s a ω
  have hprpos : 0 < prk L P ℓ p k s a ω := lt_of_lt_of_le hγ hpr.1
  have hqs := occS_nonneg L P hP πs hπs s
  have hpi : 0 ≤ alg1Policy L P ℓ p ω k s a := (hπ s).1 a
  unfold wt
  constructor
  · split_ifs
    · positivity
    · exact le_rfl
  · intro hok hocc
    rw [if_pos hok]
    apply div_le_div_of_nonneg_left (mul_nonneg hqs hpi) hocc
    linarith [hpr.2]

include hP in
/-- `∑_t Pr(t) · vl = q · Q` -/
theorem sum_vl (k m : ℕ) (hm : m + 1 = H) (π : St → A → ℝ) (hπ : IsPolicy π) (s : St) (a : A) :
    ∑ t : Fin (m + 1) → St × A, trajProb L P π t * vl L ℓ k m s a t =
      occ L P π s a * qFun L P (ℓ k) π s a := by
  have hs : L.layer s ≤ m := by have := L.layer_lt s; omega
  rw [← (Infra.trajProb_sums L P hP π hπ).2.2 m hm (ℓ k) s a hs]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  unfold vl
  rw [dif_pos hs]

include hP hπs in
theorem sum_Fx (hγ : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (k m : ℕ) (hm : m + 1 = H)
    (ω : Tape St A K H) :
    ∑ t, trajProb L P (alg1Policy L P ℓ p ω k) t * Fx L P ℓ p πs k m ω t =
      ie L P ℓ p k ω * ∑ s, ∑ a, wt L P ℓ p πs k s a ω *
        (occ L P (alg1Policy L P ℓ p ω k) s a * qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a) := by
  have hπ : IsPolicy (alg1Policy L P ℓ p ω k) := expPolicy_isPolicy _ _
  unfold Fx
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← sum_vl L P hP ℓ k m hm _ hπ s a, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  ring

/-- the support hypothesis: on the selected estimates, `q^{π_k} ≥ θ` -/
def SuppOK (k : ℕ) (ω : Tape St A K H) : Prop :=
  ie L P ℓ p k ω ≠ 0 → ∀ s a, okS L P ℓ p k s a ω → p.theta ≤ occ L P (alg1Policy L P ℓ p ω k) s a

include hP hπs in
theorem wt_le_inv_theta (hγ : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (hθ : 0 < p.theta) (k : ℕ)
    (ω : Tape St A K H) (hS : SuppOK L P ℓ p k ω) (hie : ie L P ℓ p k ω ≠ 0) (s : St) (a : A) :
    wt L P ℓ p πs k s a ω ≤ 1 / p.theta := by
  have hπ : IsPolicy (alg1Policy L P ℓ p ω k) := expPolicy_isPolicy _ _
  by_cases hok : okS L P ℓ p k s a ω
  · have hq := hS hie s a hok
    have hq0 : 0 < occ L P (alg1Policy L P ℓ p ω k) s a := lt_of_lt_of_le hθ hq
    refine le_trans ((wt_bounds L P hP ℓ p πs hπs hγ hγ1 k s a ω).2 hok hq0) ?_
    have h1 : occS L P πs s * alg1Policy L P ℓ p ω k s a ≤ 1 := by
      have := occS_le_one L P hP πs hπs s
      have := policy_le_one hπ s a
      have := occS_nonneg L P hP πs hπs s
      have := (hπ s).1 a
      nlinarith
    calc occS L P πs s * alg1Policy L P ℓ p ω k s a / occ L P (alg1Policy L P ℓ p ω k) s a
        ≤ 1 / occ L P (alg1Policy L P ℓ p ω k) s a := by gcongr
      _ ≤ 1 / p.theta := by gcongr
  · unfold wt; rw [if_neg hok]; positivity

include hP hπs in
/-- pointwise bound on the summands: `0 ≤ wt·vl ≤ H/θ`, zero off the visited set -/
theorem term_bounds (hγ : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (hθ : 0 < p.theta) (k m : ℕ)
    (hm : m + 1 = H) (hℓ : ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (ω : Tape St A K H) (hS : SuppOK L P ℓ p k ω) (hie : ie L P ℓ p k ω ≠ 0)
    (t : Fin (m + 1) → St × A) (s : St) (a : A) :
    0 ≤ wt L P ℓ p πs k s a ω * vl L ℓ k m s a t ∧
      wt L P ℓ p πs k s a ω * vl L ℓ k m s a t ≤ H / p.theta := by
  have h1 := (wt_bounds L P hP ℓ p πs hπs hγ hγ1 k s a ω).1
  have h2 := wt_le_inv_theta L P hP ℓ p πs hπs hγ hγ1 hθ k ω hS hie s a
  have h3 := vl_bounds L ℓ k m hm hℓ s a t
  refine ⟨mul_nonneg h1 h3.1, ?_⟩
  calc wt L P ℓ p πs k s a ω * vl L ℓ k m s a t ≤ 1 / p.theta * H := by
        apply mul_le_mul h2 h3.2 h3.1 (by positivity)
    _ = H / p.theta := by ring

include hP hπs in
theorem Fx_bounds (hγ : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (hθ : 0 < p.theta) (k m : ℕ)
    (hm : m + 1 = H) (hℓ : ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (ω : Tape St A K H) (hS : SuppOK L P ℓ p k ω) (t : Fin (m + 1) → St × A) :
    0 ≤ Fx L P ℓ p πs k m ω t ∧ Fx L P ℓ p πs k m ω t ≤ H * (H / p.theta) ∧
    Fx L P ℓ p πs k m ω t ^ 2 ≤
      H * ie L P ℓ p k ω * ∑ s, ∑ a, (wt L P ℓ p πs k s a ω * vl L ℓ k m s a t) ^ 2 := by
  rcases ie_cases L P ℓ p k ω with h0 | h1
  · unfold Fx; rw [h0]; simp; positivity
  have hie : ie L P ℓ p k ω ≠ 0 := by rw [h1]; norm_num
  have hb := term_bounds L P hP ℓ p πs hπs hγ hγ1 hθ k m hm hℓ ω hS hie t
  have hsum : ∑ s, ∑ a, wt L P ℓ p πs k s a ω * vl L ℓ k m s a t =
      ∑ x : St × A, wt L P ℓ p πs k x.1 x.2 ω * vl L ℓ k m x.1 x.2 t := by
    exact (Fintype.sum_prod_type' _).symm
  have hsum2 : ∑ s, ∑ a, (wt L P ℓ p πs k s a ω * vl L ℓ k m s a t) ^ 2 =
      ∑ x : St × A, (wt L P ℓ p πs k x.1 x.2 ω * vl L ℓ k m x.1 x.2 t) ^ 2 := by
    exact (Fintype.sum_prod_type' _).symm
  have hz : ∀ x ∉ visSet L m t, wt L P ℓ p πs k x.1 x.2 ω * vl L ℓ k m x.1 x.2 t = 0 := by
    intro x hx; rw [vl_eq_zero L ℓ k m x.1 x.2 t hx, mul_zero]
  unfold Fx
  rw [h1, one_mul, hsum]
  refine ⟨Finset.sum_nonneg (fun x _ => (hb x.1 x.2).1), ?_, ?_⟩
  · rw [← Finset.sum_subset (Finset.subset_univ (visSet L m t)) (fun x _ hx => hz x hx)]
    calc ∑ x ∈ visSet L m t, wt L P ℓ p πs k x.1 x.2 ω * vl L ℓ k m x.1 x.2 t
        ≤ ∑ x ∈ visSet L m t, (H : ℝ) / p.theta := Finset.sum_le_sum (fun x _ => (hb x.1 x.2).2)
      _ = (visSet L m t).card * (H / p.theta) := by simp
      _ ≤ H * (H / p.theta) := by
          gcongr
          exact_mod_cast visSet_card L m t
  · rw [hsum2, mul_one]
    exact sq_sum_le_of_support (visSet L m t) H (visSet_card L m t) _ hz

include hP hπs in
theorem Fy_bounds (hγ : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (hθ : 0 < p.theta) (hcY : 0 ≤ cY H p)
    (k m : ℕ) (hm : m + 1 = H) (hℓ : ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (ω : Tape St A K H) (hS : SuppOK L P ℓ p k ω) (t : Fin (m + 1) → St × A) :
    0 ≤ Fy L P ℓ p πs k m ω t ∧ Fy L P ℓ p πs k m ω t ≤ cY H p * (H * (H / p.theta) ^ 2) := by
  rcases ie_cases L P ℓ p k ω with h0 | h1
  · unfold Fy; rw [h0]; simp; positivity
  have hie : ie L P ℓ p k ω ≠ 0 := by rw [h1]; norm_num
  have hb := term_bounds L P hP ℓ p πs hπs hγ hγ1 hθ k m hm hℓ ω hS hie t
  have hsum2 : ∑ s, ∑ a, (wt L P ℓ p πs k s a ω * vl L ℓ k m s a t) ^ 2 =
      ∑ x : St × A, (wt L P ℓ p πs k x.1 x.2 ω * vl L ℓ k m x.1 x.2 t) ^ 2 := by
    exact (Fintype.sum_prod_type' _).symm
  have hz : ∀ x ∉ visSet L m t, (wt L P ℓ p πs k x.1 x.2 ω * vl L ℓ k m x.1 x.2 t) ^ 2 = 0 := by
    intro x hx; rw [vl_eq_zero L ℓ k m x.1 x.2 t hx, mul_zero]; norm_num
  unfold Fy
  rw [h1, mul_one, hsum2]
  refine ⟨mul_nonneg hcY (Finset.sum_nonneg (fun x _ => sq_nonneg _)), ?_⟩
  gcongr
  rw [← Finset.sum_subset (Finset.subset_univ (visSet L m t)) (fun x _ hx => hz x hx)]
  calc ∑ x ∈ visSet L m t, (wt L P ℓ p πs k x.1 x.2 ω * vl L ℓ k m x.1 x.2 t) ^ 2
      ≤ ∑ x ∈ visSet L m t, ((H : ℝ) / p.theta) ^ 2 :=
        Finset.sum_le_sum (fun x _ => pow_le_pow_left₀ (hb x.1 x.2).1 (hb x.1 x.2).2 2)
    _ = (visSet L m t).card * (H / p.theta) ^ 2 := by simp
    _ ≤ H * (H / p.theta) ^ 2 := by
        gcongr
        exact_mod_cast visSet_card L m t

end E

end IntroDelayAMDP.A9P


namespace IntroDelayAMDP.A9P

open MeasureTheory IntroDelayAMDP

open Classical

theorem tape_prob {St A : Type} [Fintype St] [Fintype A] (K H : ℕ) :
    IsProbabilityMeasure (tapeMeasure St A K H) := by
  unfold tapeMeasure; infer_instance

attribute [local instance] tape_prob

section F
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (πs : St → A → ℝ) (hπs : IsPolicy πs)

include hP in
theorem goodEvent_meas (k : ℕ) :
    MeasurableSet[tapeFilt St A K H k] (goodEvent K L P ℓ p k) := by
  have : goodEvent K L P ℓ p k =
      ⋂ j ∈ Finset.range (k + 1), {ω : Tape St A K H | P ∈ alg1Conf L P ℓ p ω j} := by
    ext ω
    simp only [goodEvent, Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_range]
    exact ⟨fun h j hj => h j (by omega), fun h j hj => h j (by omega)⟩
  rw [this]
  refine Finset.measurableSet_biInter _ (fun j hj => ?_)
  have hj : j ≤ k := by simp at hj; omega
  exact filt_mono L P hP ℓ p hj _
    (runState_measSet L P hP ℓ p j (fun σ => P ∈ confSet L p.beta σ.obs))

theorem early_lt {k : ℕ} (h : early (K := K) p k) : k < K := by
  unfold early at h; omega

theorem ie_ne_zero {k : ℕ} {ω : Tape St A K H} (h : ie L P ℓ p k ω ≠ 0) :
    early (K := K) p k ∧ ω ∈ goodEvent K L P ℓ p k := by
  unfold ie at h
  split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

theorem ie_zero_of_le {k : ℕ} (hk : K ≤ k) (ω : Tape St A K H) : ie L P ℓ p k ω = 0 := by
  by_contra h
  have := early_lt p (ie_ne_zero L P ℓ p h).1
  omega

include hP in
theorem ie_meas (k : ℕ) : Measurable[tapeFilt St A K H k] (ie L P ℓ p k) := by
  unfold ie
  by_cases he : early (K := K) p k
  · simp only [he, true_and]
    exact Measurable.ite (goodEvent_meas L P hP ℓ p k) measurable_const measurable_const
  · simp only [he, false_and, if_false]
    exact measurable_const

include hP in
theorem qLow_le_occ (k : ℕ) (ω : Tape St A K H) (hG : ω ∈ goodEvent K L P ℓ p k)
    (s : St) (a : A) :
    alg1QLow L P ℓ p ω k s a ≤ occ L P (alg1Policy L P ℓ p ω k) s a := by
  have hmem : P ∈ alg1Conf L P ℓ p ω k := hG k le_rfl
  have hπ : IsPolicy (alg1Policy L P ℓ p ω k) := expPolicy_isPolicy _ _
  unfold alg1QLow qLow
  refine ciInf_le ⟨0, ?_⟩ (⟨P, hmem⟩ : alg1Conf L P ℓ p ω k)
  rintro x ⟨P', rfl⟩
  exact occ_nonneg L (P' : St → A → St → ℝ) P'.2.1 _ hπ s a

include hP in
theorem suppOK_all (k : ℕ) (ω : Tape St A K H) : SuppOK L P ℓ p k ω := by
  intro hie s a hok
  exact le_trans hok.1 (qLow_le_occ L P hP ℓ p k ω (ie_ne_zero L P ℓ p hie).2 s a)

include hP in
theorem prk_meas (k : ℕ) (s : St) (a : A) :
    Measurable[tapeFilt St A K H k] (prk L P ℓ p k s a) :=
  runState_meas L P hP ℓ p k
    (fun σ => p.gamma + (1 - p.gamma) * occ L P (expPolicy p.eta σ.cumG) s a / 2)

include hP in
theorem pol_meas (k : ℕ) (s : St) (a : A) :
    Measurable[tapeFilt St A K H k] (fun ω => alg1Policy L P ℓ p ω k s a) :=
  runState_meas L P hP ℓ p k (fun σ => expPolicy p.eta σ.cumG s a)

include hP in
theorem occk_meas (k : ℕ) (s : St) (a : A) :
    Measurable[tapeFilt St A K H k] (fun ω => occ L P (alg1Policy L P ℓ p ω k) s a) :=
  runState_meas L P hP ℓ p k (fun σ => occ L P (expPolicy p.eta σ.cumG) s a)

include hP in
theorem okS_measSet (k : ℕ) (s : St) (a : A) :
    MeasurableSet[tapeFilt St A K H k] {ω | okS L P ℓ p k s a ω} :=
  runState_measSet L P hP ℓ p k (fun σ =>
    p.theta ≤ qLow L (confSet L p.beta σ.obs) (expPolicy p.eta σ.cumG) s a ∧
      ((((Finset.range k).filter (fun k' => σ.active k' s a)).card : ℕ) : ℝ) < p.nu)

include hP in
theorem wt_meas (k : ℕ) (s : St) (a : A) :
    Measurable[tapeFilt St A K H k] (wt L P ℓ p πs k s a) := by
  have h1 := okS_measSet (K := K) L P hP ℓ p k s a
  have h2 : Measurable[tapeFilt St A K H k] (fun ω =>
      occS L P πs s * alg1Policy L P ℓ p ω k s a / (2 * prk L P ℓ p k s a ω)) :=
    (measurable_const.mul (pol_meas L P hP ℓ p k s a)).div
      (measurable_const.mul (prk_meas L P hP ℓ p k s a))
  unfold wt
  exact Measurable.ite h1 h2 measurable_const

include hP in
theorem trajProb_meas (k : ℕ) {h : ℕ} (t : Fin (h + 1) → St × A) :
    Measurable[tapeFilt St A K H k] (fun ω => trajProb L P (alg1Policy L P ℓ p ω k) t) :=
  runState_meas L P hP ℓ p k (fun σ => trajProb L P (expPolicy p.eta σ.cumG) t)

include hP in
theorem Fx_meas (k m : ℕ) (t : Fin (m + 1) → St × A) :
    Measurable[tapeFilt St A K H k] (fun ω => Fx L P ℓ p πs k m ω t) := by
  unfold Fx
  refine (ie_meas L P hP ℓ p k).mul (Finset.measurable_sum _ (fun s _ =>
    Finset.measurable_sum _ (fun a _ => (wt_meas L P hP ℓ p πs k s a).mul measurable_const)))

include hP in
theorem Fy_meas (k m : ℕ) (t : Fin (m + 1) → St × A) :
    Measurable[tapeFilt St A K H k] (fun ω => Fy L P ℓ p πs k m ω t) := by
  unfold Fy
  refine (measurable_const.mul (ie_meas L P hP ℓ p k)).mul (Finset.measurable_sum _ (fun s _ =>
    Finset.measurable_sum _ (fun a _ =>
      ((wt_meas L P hP ℓ p πs k s a).mul measurable_const).pow_const 2)))

include hP in
theorem Vk_meas (k : ℕ) : Measurable[tapeFilt St A K H k] (Vk L P ℓ p πs k) := by
  unfold Vk
  refine (ie_meas L P hP ℓ p k).mul (Finset.measurable_sum _ (fun s _ =>
    Finset.measurable_sum _ (fun a _ => Measurable.ite (okS_measSet L P hP ℓ p k s a)
      ((measurable_const.mul (pol_meas L P hP ℓ p k s a)).div (occk_meas L P hP ℓ p k s a))
      measurable_const)))

theorem Fx_zero {k m : ℕ} (hk : K ≤ k) (ω : Tape St A K H) (t : Fin (m + 1) → St × A) :
    Fx L P ℓ p πs k m ω t = 0 := by
  unfold Fx; rw [ie_zero_of_le L P ℓ p hk]; simp

theorem Fy_zero {k m : ℕ} (hk : K ≤ k) (ω : Tape St A K H) (t : Fin (m + 1) → St × A) :
    Fy L P ℓ p πs k m ω t = 0 := by
  unfold Fy; rw [ie_zero_of_le L P ℓ p hk]; simp

include hP in
/-- the conditional law of the trajectory, extended to all episodes -/
theorem condExp_gen (k m : ℕ) (hm : m + 1 = H)
    (F : Tape St A K H → (Fin (m + 1) → St × A) → ℝ)
    (hF : ∀ t, Measurable[tapeFilt St A K H k] (fun ω => F ω t))
    (hB : ∃ B : ℝ, ∀ ω t, |F ω t| ≤ B) (hz : K ≤ k → ∀ ω t, F ω t = 0) :
    (tapeMeasure St A K H)[fun ω => F ω (tr L P ℓ p k m ω) | tapeFilt St A K H k]
      =ᵐ[tapeMeasure St A K H]
        fun ω => ∑ t, trajProb L P (alg1Policy L P ℓ p ω k) t * F ω t := by
  by_cases hk : k < K
  · exact Infra.traj_condExp L P hP ℓ p k hk m (by omega) F hF hB
  · have hz' := hz (by omega)
    have h1 : (fun ω => F ω (tr L P ℓ p k m ω)) = 0 := funext (fun ω => hz' ω _)
    rw [h1, condExp_zero]
    filter_upwards with ω
    simp [hz' ω]

/-- the loss-to-go as a finite sum over the trajectory prefix -/
theorem lossToGo_eq (m : ℕ) (hm : m + 1 = H) (c : St → A → ℝ) (τ : ℕ → St × A) (h : ℕ) :
    lossToGo c H τ h = ∑ i : Fin (m + 1), (if h ≤ (i : ℕ) then c (τ i).1 (τ i).2 else 0) := by
  unfold lossToGo
  rw [Fin.sum_univ_eq_sum_range (fun i => if h ≤ i then c (τ i).1 (τ i).2 else 0) (m + 1),
    ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i; simp; omega

include hP in
theorem Lh_meas (k m : ℕ) (hm : m + 1 = H) (s : St) :
    Measurable[tapeFilt St A K H (k + 1)]
      (fun ω => lossToGo (ℓ k) H (alg1Traj L P ℓ p ω k) (L.layer s)) := by
  have := eval_traj_meas (K := K) L P hP ℓ p k m
    (fun _ t => ∑ i : Fin (m + 1), (if L.layer s ≤ (i : ℕ) then ℓ k (t i).1 (t i).2 else 0))
    (fun t => measurable_const)
  simp only at this
  convert this using 2 with ω
  exact lossToGo_eq m hm (ℓ k) _ _

/-- `vl` at the realized trajectory -/
theorem vl_tr (k m : ℕ) (hm : m + 1 = H) (s : St) (a : A) (ω : Tape St A K H) :
    vl L ℓ k m s a (tr L P ℓ p k m ω) =
      if alg1Traj L P ℓ p ω k (L.layer s) = (s, a) then
        lossToGo (ℓ k) H (alg1Traj L P ℓ p ω k) (L.layer s) else 0 := by
  have hs : L.layer s ≤ m := by have := L.layer_lt s; omega
  unfold vl tr
  rw [dif_pos hs, lossToGo_eq m hm]

end F

end IntroDelayAMDP.A9P


namespace IntroDelayAMDP.A9P

open MeasureTheory IntroDelayAMDP

open Classical

section G
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (πs : St → A → ℝ) (hπs : IsPolicy πs)

noncomputable def mX (k m : ℕ) (ω : Tape St A K H) : ℝ :=
  ∑ t, trajProb L P (alg1Policy L P ℓ p ω k) t * Fx L P ℓ p πs k m ω t

noncomputable def mX2 (k m : ℕ) (ω : Tape St A K H) : ℝ :=
  ∑ t, trajProb L P (alg1Policy L P ℓ p ω k) t * Fx L P ℓ p πs k m ω t ^ 2

noncomputable def mY (k m : ℕ) (ω : Tape St A K H) : ℝ :=
  ∑ t, trajProb L P (alg1Policy L P ℓ p ω k) t * Fy L P ℓ p πs k m ω t

include hP in
theorem sum_vl_sq (k m : ℕ) (hm : m + 1 = H) (hℓ : ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (π : St → A → ℝ) (hπ : IsPolicy π) (s : St) (a : A) :
    ∑ t : Fin (m + 1) → St × A, trajProb L P π t * vl L ℓ k m s a t ^ 2 ≤
      (H : ℝ) ^ 2 * occ L P π s a := by
  have hq := qFun_bounds L P hP π hπ (ℓ k) hℓ s a
  have ho := occ_nonneg L P hP π hπ s a
  calc ∑ t : Fin (m + 1) → St × A, trajProb L P π t * vl L ℓ k m s a t ^ 2
      ≤ ∑ t : Fin (m + 1) → St × A, (H : ℝ) * (trajProb L P π t * vl L ℓ k m s a t) := by
        refine Finset.sum_le_sum (fun t _ => ?_)
        have h1 := vl_bounds L ℓ k m hm hℓ s a t
        have h2 := trajProb_nonneg L P hP.1 π (fun s a => (hπ s).1 a) t
        have : vl L ℓ k m s a t ^ 2 ≤ H * vl L ℓ k m s a t := by nlinarith
        nlinarith
    _ = (H : ℝ) * (occ L P π s a * qFun L P (ℓ k) π s a) := by
        rw [← Finset.mul_sum, sum_vl L P hP ℓ k m hm π hπ s a]
    _ ≤ (H : ℝ) ^ 2 * occ L P π s a := by
        have : occ L P π s a * qFun L P (ℓ k) π s a ≤ occ L P π s a * H :=
          mul_le_mul_of_nonneg_left hq.2 ho
        nlinarith [Nat.cast_nonneg (α := ℝ) H]

include hP hπs in
theorem wt_sq_occ (hγ : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (hθ : 0 < p.theta) (k : ℕ)
    (ω : Tape St A K H) (hie : ie L P ℓ p k ω ≠ 0) (s : St) (a : A) :
    wt L P ℓ p πs k s a ω ^ 2 * occ L P (alg1Policy L P ℓ p ω k) s a ≤
      (if okS L P ℓ p k s a ω then
        occS L P πs s * alg1Policy L P ℓ p ω k s a / occ L P (alg1Policy L P ℓ p ω k) s a
        else 0) := by
  have hπ : IsPolicy (alg1Policy L P ℓ p ω k) := expPolicy_isPolicy _ _
  by_cases hok : okS L P ℓ p k s a ω
  · rw [if_pos hok]
    have hq := suppOK_all L P hP ℓ p k ω hie s a hok
    have hq0 : 0 < occ L P (alg1Policy L P ℓ p ω k) s a := lt_of_lt_of_le hθ hq
    have hw := (wt_bounds L P hP ℓ p πs hπs hγ hγ1 k s a ω)
    have hw2 := hw.2 hok hq0
    set q := occ L P (alg1Policy L P ℓ p ω k) s a
    set x := occS L P πs s * alg1Policy L P ℓ p ω k s a
    have hx0 : 0 ≤ x := mul_nonneg (occS_nonneg L P hP πs hπs s) ((hπ s).1 a)
    have hx1 : x ≤ 1 := by
      have := occS_le_one L P hP πs hπs s
      have := policy_le_one hπ s a
      have := occS_nonneg L P hP πs hπs s
      have := (hπ s).1 a
      nlinarith
    have h1 : wt L P ℓ p πs k s a ω ^ 2 * q ≤ (x / q) ^ 2 * q := by
      gcongr
      exact hw.1
    refine le_trans h1 ?_
    rw [div_pow, div_mul_eq_mul_div, sq, sq, mul_assoc, mul_div_assoc]
    rw [show q * q = q * q from rfl, mul_comm q q] at *
    have : x * (x * q / (q * q)) = x * x / q := by field_simp
    rw [this]
    apply div_le_div_of_nonneg_right _ hq0.le
    nlinarith
  · rw [if_neg hok]; unfold wt; rw [if_neg hok]; simp

include hP hπs in
theorem mX2_le (hγ : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (hθ : 0 < p.theta) (k m : ℕ)
    (hm : m + 1 = H) (hℓ : ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) (ω : Tape St A K H) :
    mX2 L P ℓ p πs k m ω ≤ (H : ℝ) ^ 3 * Vk L P ℓ p πs k ω := by
  have hπ : IsPolicy (alg1Policy L P ℓ p ω k) := expPolicy_isPolicy _ _
  rcases ie_cases L P ℓ p k ω with h0 | h1
  · unfold mX2 Vk Fx; rw [h0]; simp
  have hie : ie L P ℓ p k ω ≠ 0 := by rw [h1]; norm_num
  have hS := suppOK_all L P hP ℓ p k ω
  unfold mX2
  calc ∑ t, trajProb L P (alg1Policy L P ℓ p ω k) t * Fx L P ℓ p πs k m ω t ^ 2
      ≤ ∑ t, trajProb L P (alg1Policy L P ℓ p ω k) t *
          ((H : ℝ) * ∑ s, ∑ a, (wt L P ℓ p πs k s a ω * vl L ℓ k m s a t) ^ 2) := by
        refine Finset.sum_le_sum (fun t _ => ?_)
        have := (Fx_bounds L P hP ℓ p πs hπs hγ hγ1 hθ k m hm hℓ ω hS t).2.2
        rw [h1, mul_one] at this
        exact mul_le_mul_of_nonneg_left this
          (trajProb_nonneg L P hP.1 _ (fun s a => (hπ s).1 a) t)
    _ = (H : ℝ) * ∑ s, ∑ a, wt L P ℓ p πs k s a ω ^ 2 *
          ∑ t, trajProb L P (alg1Policy L P ℓ p ω k) t * vl L ℓ k m s a t ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        refine Finset.sum_congr rfl (fun t _ => ?_)
        ring
    _ ≤ (H : ℝ) * ∑ s, ∑ a, wt L P ℓ p πs k s a ω ^ 2 *
          ((H : ℝ) ^ 2 * occ L P (alg1Policy L P ℓ p ω k) s a) := by
        gcongr with s _ a _
        exact sum_vl_sq L P hP ℓ k m hm hℓ _ hπ s a
    _ = (H : ℝ) ^ 3 * ∑ s, ∑ a,
          wt L P ℓ p πs k s a ω ^ 2 * occ L P (alg1Policy L P ℓ p ω k) s a := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun a _ => ?_))
        ring
    _ ≤ (H : ℝ) ^ 3 * Vk L P ℓ p πs k ω := by
        unfold Vk
        rw [h1, one_mul]
        gcongr with s _ a _
        exact wt_sq_occ L P hP ℓ p πs hπs hγ hγ1 hθ k ω hie s a

include hP hπs in
theorem mY_le (hγ : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (hθ : 0 < p.theta) (hcY : 0 ≤ cY H p)
    (k m : ℕ) (hm : m + 1 = H) (hℓ : ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) (ω : Tape St A K H) :
    mY L P ℓ p πs k m ω ≤ cY H p * (H : ℝ) ^ 2 * Vk L P ℓ p πs k ω := by
  have hπ : IsPolicy (alg1Policy L P ℓ p ω k) := expPolicy_isPolicy _ _
  rcases ie_cases L P ℓ p k ω with h0 | h1
  · unfold mY Vk Fy; rw [h0]; simp
  have hie : ie L P ℓ p k ω ≠ 0 := by rw [h1]; norm_num
  unfold mY Fy
  rw [h1, mul_one]
  calc ∑ t, trajProb L P (alg1Policy L P ℓ p ω k) t *
        (cY H p * ∑ s, ∑ a, (wt L P ℓ p πs k s a ω * vl L ℓ k m s a t) ^ 2)
      = cY H p * ∑ s, ∑ a, wt L P ℓ p πs k s a ω ^ 2 *
          ∑ t, trajProb L P (alg1Policy L P ℓ p ω k) t * vl L ℓ k m s a t ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        refine Finset.sum_congr rfl (fun t _ => ?_)
        ring
    _ ≤ cY H p * ∑ s, ∑ a, wt L P ℓ p πs k s a ω ^ 2 *
          ((H : ℝ) ^ 2 * occ L P (alg1Policy L P ℓ p ω k) s a) := by
        gcongr with s _ a _
        exact sum_vl_sq L P hP ℓ k m hm hℓ _ hπ s a
    _ = cY H p * (H : ℝ) ^ 2 * ∑ s, ∑ a,
          wt L P ℓ p πs k s a ω ^ 2 * occ L P (alg1Policy L P ℓ p ω k) s a := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun a _ => ?_))
        ring
    _ ≤ cY H p * (H : ℝ) ^ 2 * Vk L P ℓ p πs k ω := by
        unfold Vk
        rw [h1, one_mul]
        gcongr with s _ a _
        exact wt_sq_occ L P hP ℓ p πs hπs hγ hγ1 hθ k ω hie s a

include hP hπs in
/-- per-pair comparison of `q⋆ π Q` with the conditional mean of `X_k` -/
theorem pair_le (hγ : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (hθ : 0 < p.theta)
    (hγe : p.gamma = p.eta * (H : ℝ) ^ 2) (k : ℕ) (hℓ : ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (ω : Tape St A K H) (hie : ie L P ℓ p k ω = 1)
    (hunf : ∀ s a, (alg1Unfinished L P ℓ p ω k s a : ℝ) < p.nu) (s : St) (a : A) :
    occS L P πs s * alg1Policy L P ℓ p ω k s a * qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a ≤
      wt L P ℓ p πs k s a ω *
          (occ L P (alg1Policy L P ℓ p ω k) s a * qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a) +
        occS L P πs s * ((H : ℝ) * (alg1Policy L P ℓ p ω k s a *
          (if alg1QLow L P ℓ p ω k s a < p.theta then 1 else 0))) +
        2 * p.eta * (H : ℝ) ^ 3 * (if okS L P ℓ p k s a ω then
          occS L P πs s * alg1Policy L P ℓ p ω k s a / occ L P (alg1Policy L P ℓ p ω k) s a
          else 0) := by
  have hπ : IsPolicy (alg1Policy L P ℓ p ω k) := expPolicy_isPolicy _ _
  have hQ := qFun_bounds L P hP _ hπ (ℓ k) hℓ s a
  have hqs := occS_nonneg L P hP πs hπs s
  have hpi := (hπ s).1 a
  have hqsπ0 : 0 ≤ occS L P πs s * alg1Policy L P ℓ p ω k s a := mul_nonneg hqs hpi
  have hη0 : 0 ≤ p.eta := by
    have hH : (0:ℝ) < (H : ℝ) ^ 2 := by
      have := L.layer_lt s
      have : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
      positivity
    by_contra hneg; push_neg at hneg
    have : p.eta * (H : ℝ) ^ 2 < 0 := mul_neg_of_neg_of_pos hneg hH
    linarith
  by_cases hok : okS L P ℓ p k s a ω
  · rw [if_pos hok]
    have hie' : ie L P ℓ p k ω ≠ 0 := by rw [hie]; norm_num
    have hq := suppOK_all L P hP ℓ p k ω hie' s a hok
    have hq0 : 0 < occ L P (alg1Policy L P ℓ p ω k) s a := lt_of_lt_of_le hθ hq
    have hpr := prk_ge L P hP ℓ p hγ.le hγ1 k s a ω
    have hprpos : 0 < prk L P ℓ p k s a ω := lt_of_lt_of_le hγ hpr.1
    set q := occ L P (alg1Policy L P ℓ p ω k) s a
    set x := occS L P πs s * alg1Policy L P ℓ p ω k s a
    set Q := qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a
    set pr := prk L P ℓ p k s a ω
    have hwt : wt L P ℓ p πs k s a ω = x / (2 * pr) := by unfold wt; rw [if_pos hok]
    rw [hwt]
    have hprdef : pr = p.gamma + (1 - p.gamma) * q / 2 := rfl
    -- x Q - x/(2pr) q Q = x Q (2 pr - q)/(2 pr) ≤ x Q γ / pr ≤ 2 γ H x / q
    have key : x * Q - x / (2 * pr) * (q * Q) ≤ 2 * p.eta * (H : ℝ) ^ 3 * (x / q) := by
      have e1 : x * Q - x / (2 * pr) * (q * Q) = x * Q * (2 * pr - q) / (2 * pr) := by
        field_simp
      rw [e1]
      have h2 : 2 * pr - q ≤ 2 * p.gamma := by
        rw [hprdef]; nlinarith
      have h3 : x * Q * (2 * pr - q) / (2 * pr) ≤ x * H * (2 * p.gamma) / (2 * pr) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        have h2' : 0 ≤ 2 * pr - q := by rw [hprdef]; nlinarith
        have : x * Q ≤ x * H := mul_le_mul_of_nonneg_left hQ.2 hqsπ0
        calc x * Q * (2 * pr - q) ≤ x * H * (2 * pr - q) :=
              mul_le_mul_of_nonneg_right this h2'
          _ ≤ x * H * (2 * p.gamma) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg hqsπ0 (Nat.cast_nonneg H))
      refine le_trans h3 ?_
      rw [hγe]
      rw [div_le_iff₀ (by linarith)]
      have h4 : q ≤ 2 * pr := by linarith [hpr.2]
      have : x * (H : ℝ) * (2 * (p.eta * (H : ℝ) ^ 2)) = 2 * p.eta * (H : ℝ) ^ 3 * x := by ring
      rw [this]
      have h5 : 2 * p.eta * (H : ℝ) ^ 3 * x / q * q = 2 * p.eta * (H : ℝ) ^ 3 * x := by
        field_simp
      have h6 : 0 ≤ 2 * p.eta * (H : ℝ) ^ 3 * (x / q) := by positivity
      calc 2 * p.eta * (H : ℝ) ^ 3 * x = 2 * p.eta * (H : ℝ) ^ 3 * (x / q) * q := by
            field_simp
        _ ≤ 2 * p.eta * (H : ℝ) ^ 3 * (x / q) * (2 * pr) :=
            mul_le_mul_of_nonneg_left h4 h6
    have hb : 0 ≤ occS L P πs s * ((H : ℝ) * (alg1Policy L P ℓ p ω k s a *
        (if alg1QLow L P ℓ p ω k s a < p.theta then 1 else 0))) := by
      apply mul_nonneg hqs (mul_nonneg (Nat.cast_nonneg H) (mul_nonneg hpi ?_))
      split_ifs <;> norm_num
    linarith
  · rw [if_neg hok]
    have hw : wt L P ℓ p πs k s a ω = 0 := by unfold wt; rw [if_neg hok]
    rw [hw]
    have hlow : alg1QLow L P ℓ p ω k s a < p.theta := by
      by_contra hc; push_neg at hc
      exact hok ⟨hc, hunf s a⟩
    rw [if_pos hlow]
    have : occS L P πs s * alg1Policy L P ℓ p ω k s a * qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a
        ≤ occS L P πs s * alg1Policy L P ℓ p ω k s a * H :=
      mul_le_mul_of_nonneg_left hQ.2 hqsπ0
    nlinarith

include hP hπs in
theorem Vk_le (hθ : 0 < p.theta) (k : ℕ) (ω : Tape St A K H) :
    Vk L P ℓ p πs k ω ≤ ∑ s, occS L P πs s * ∑ a, alg1Policy L P ℓ p ω k s a *
      (if p.theta ≤ alg1QLow L P ℓ p ω k s a then 1 / alg1QLow L P ℓ p ω k s a else 0) := by
  have hπ : IsPolicy (alg1Policy L P ℓ p ω k) := expPolicy_isPolicy _ _
  have hR : 0 ≤ ∑ s, occS L P πs s * ∑ a, alg1Policy L P ℓ p ω k s a *
      (if p.theta ≤ alg1QLow L P ℓ p ω k s a then 1 / alg1QLow L P ℓ p ω k s a else 0) := by
    refine Finset.sum_nonneg (fun s _ => mul_nonneg (occS_nonneg L P hP πs hπs s)
      (Finset.sum_nonneg (fun a _ => mul_nonneg ((hπ s).1 a) ?_)))
    split_ifs with h
    · exact div_nonneg zero_le_one (le_trans hθ.le h)
    · exact le_rfl
  rcases ie_cases L P ℓ p k ω with h0 | h1
  · unfold Vk; rw [h0, zero_mul]; exact hR
  have hie : ie L P ℓ p k ω ≠ 0 := by rw [h1]; norm_num
  have hG := (ie_ne_zero L P ℓ p hie).2
  unfold Vk
  rw [h1, one_mul]
  refine Finset.sum_le_sum (fun s _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  by_cases hok : okS L P ℓ p k s a ω
  · rw [if_pos hok, if_pos hok.1]
    have hl := qLow_le_occ L P hP ℓ p k ω hG s a
    have hl0 : 0 < alg1QLow L P ℓ p ω k s a := lt_of_lt_of_le hθ hok.1
    have hx0 : 0 ≤ occS L P πs s * alg1Policy L P ℓ p ω k s a :=
      mul_nonneg (occS_nonneg L P hP πs hπs s) ((hπ s).1 a)
    calc occS L P πs s * alg1Policy L P ℓ p ω k s a / occ L P (alg1Policy L P ℓ p ω k) s a
        ≤ occS L P πs s * alg1Policy L P ℓ p ω k s a / alg1QLow L P ℓ p ω k s a :=
          div_le_div_of_nonneg_left hx0 hl0 hl
      _ = occS L P πs s * (alg1Policy L P ℓ p ω k s a * (1 / alg1QLow L P ℓ p ω k s a)) := by
          ring
  · rw [if_neg hok]
    apply mul_nonneg (occS_nonneg L P hP πs hπs s) (mul_nonneg ((hπ s).1 a) ?_)
    split_ifs with h
    · exact div_nonneg zero_le_one (le_trans hθ.le h)
    · exact le_rfl

end G

end IntroDelayAMDP.A9P


namespace IntroDelayAMDP.A9P

open MeasureTheory IntroDelayAMDP

open Classical

/-! ## Parameter arithmetic -/

theorem arith_P1 (C ι ν η H θ cY : ℝ) (hC : 40 ≤ C) (hι : 1 ≤ ι) (hν : 10 ≤ ν) (hη : 0 < η)
    (hH : 1 ≤ H) (hθ : θ = C ^ 2 * η * H ^ 2 * (ν + H) * ι) (hcY : cY = (1 + 4 * (ν + 1) * H) * η) :
    cY * H ≤ θ / 2 := by
  subst hθ hcY
  have h1 : (1 + 4 * (ν + 1) * H) * H ≤ 5 * (H ^ 2 * (ν + H)) := by nlinarith
  have hC2 : 1600 ≤ C ^ 2 := by nlinarith
  have hZ : 0 ≤ H ^ 2 * (ν + H) * η := by positivity
  have h2 : 1600 * (H ^ 2 * (ν + H) * η) ≤ C ^ 2 * ι * (H ^ 2 * (ν + H) * η) := by
    apply mul_le_mul_of_nonneg_right _ hZ; nlinarith
  calc (1 + 4 * (ν + 1) * H) * η * H = (1 + 4 * (ν + 1) * H) * H * η := by ring
    _ ≤ 5 * (H ^ 2 * (ν + H)) * η := mul_le_mul_of_nonneg_right h1 hη.le
    _ ≤ C ^ 2 * η * H ^ 2 * (ν + H) * ι / 2 := by nlinarith

theorem arith_P2 (C ν η H cY : ℝ) (hC : 40 ≤ C) (hν : 10 ≤ ν) (hη : 0 < η)
    (hH : 1 ≤ H) (hcY : cY = (1 + 4 * (ν + 1) * H) * η) :
    5 / 2 * η * H ^ 3 + 2 * (cY * H ^ 2) ≤ 1 / 2 * (C * ν) * η * H ^ 3 := by
  subst hcY
  have h1 : 1 + 4 * (ν + 1) * H ≤ 6 * ν * H := by nlinarith
  have hW : 0 ≤ η * H ^ 2 := by positivity
  have h2 : (1 + 4 * (ν + 1) * H) * (η * H ^ 2) ≤ 6 * ν * H * (η * H ^ 2) :=
    mul_le_mul_of_nonneg_right h1 hW
  have h3 : 0 ≤ ν * η * H ^ 3 := by positivity
  have h4 : 0 ≤ η * H ^ 3 := by positivity
  have h5 : 20 * (ν * η * H ^ 3) ≤ 1 / 2 * C * (ν * η * H ^ 3) := by
    apply mul_le_mul_of_nonneg_right _ h3; linarith
  nlinarith

theorem arith_P3 (C ι ν η H θ cY : ℝ) (hC : 40 ≤ C) (hι : 1 ≤ ι) (hν : 10 ≤ ν) (hη : 0 < η)
    (hH : 1 ≤ H) (hθ : θ = C ^ 2 * η * H ^ 2 * (ν + H) * ι) (hcY : cY = (1 + 4 * (ν + 1) * H) * η) :
    cY * (H * (H / θ) ^ 2) ≤ 1 / η := by
  have hνH : 0 < ν + H := by linarith
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have h1 : (1 + 4 * (ν + 1) * H) ≤ 5 * (H * (ν + H)) := by nlinarith
  have hC4 : 5 ≤ C ^ 4 * ι ^ 2 * (ν + H) := by
    have : 1600 ≤ C ^ 2 := by nlinarith
    have : 1 ≤ ι ^ 2 := by nlinarith
    have : 11 ≤ ν + H := by linarith
    have : 1600 ≤ C ^ 2 * ι ^ 2 := by nlinarith
    have : 1600 * 1600 ≤ C ^ 4 * ι ^ 2 := by nlinarith
    nlinarith
  rw [div_pow, le_div_iff₀ hη]
  have e : cY * (H * (H ^ 2 / θ ^ 2)) * η = cY * H ^ 3 * η / θ ^ 2 := by
    field_simp
  rw [e, div_le_one (by positivity)]
  rw [hcY, hθ]
  have hZ : 0 ≤ H ^ 4 * (ν + H) * η ^ 2 := by
    have : 0 < ν + H := by linarith
    positivity
  calc (1 + 4 * (ν + 1) * H) * η * H ^ 3 * η = (1 + 4 * (ν + 1) * H) * (H ^ 3 * η ^ 2) := by ring
    _ ≤ 5 * (H * (ν + H)) * (H ^ 3 * η ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 5 * (H ^ 4 * (ν + H) * η ^ 2) := by ring
    _ ≤ C ^ 4 * ι ^ 2 * (ν + H) * (H ^ 4 * (ν + H) * η ^ 2) := mul_le_mul_of_nonneg_right hC4 hZ
    _ = (C ^ 2 * η * H ^ 2 * (ν + H) * ι) ^ 2 := by ring

theorem arith_P4 (C ι ν η H θ M : ℝ) (hC : 40 ≤ C) (hι : 1 ≤ ι) (hν : 10 ≤ ν) (hη : 0 < η)
    (hH : 1 ≤ H) (hηle : η ≤ 1 / (C ^ 3 * H ^ 2 * (ν + H) * ι))
    (hθ : θ = C ^ 2 * η * H ^ 2 * (ν + H) * ι) (hM : M ≤ 4 * ι / θ + 1) :
    (M + 1) * H ^ 2 ≤ 3 / η := by
  have hνH : 0 < ν + H := by linarith
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hD : 0 < C ^ 3 * H ^ 2 * (ν + H) * ι := by positivity
  have hηH : η * H ^ 2 ≤ 1 := by
    rw [le_div_iff₀ hD] at hηle
    have : 1 ≤ C ^ 3 * (ν + H) * ι := by
      have : 64000 ≤ C ^ 3 := by nlinarith
      have : 1 ≤ (ν + H) * ι := by nlinarith
      nlinarith
    nlinarith [mul_nonneg hη.le (sq_nonneg H)]
  have h1 : 4 * ι / θ * H ^ 2 ≤ 1 / η := by
    rw [hθ]
    have e : 4 * ι / (C ^ 2 * η * H ^ 2 * (ν + H) * ι) * H ^ 2 = 4 / (C ^ 2 * (ν + H)) * (1 / η) := by
      field_simp
    rw [e]
    have : 4 / (C ^ 2 * (ν + H)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h1η : 0 ≤ 1 / η := by positivity
    nlinarith
  have h2 : H ^ 2 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  have h3 : (M + 1) * H ^ 2 ≤ (4 * ι / θ + 2) * H ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  have : (4 * ι / θ + 2) * H ^ 2 = 4 * ι / θ * H ^ 2 + 2 * H ^ 2 := by ring
  have h4 : 3 / η = 1 / η + 2 * (1 / η) := by ring
  linarith

/-! ## Per-run objects -/

section H
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (πs : St → A → ℝ) (hπs : IsPolicy πs)

noncomputable def cc (k : ℕ) (s : St) (a : A) (ω : Tape St A K H) : ℝ :=
  if k < K then occS L P πs s * alg1Policy L P ℓ p ω k s a *
    lossToGo (ℓ k) H (alg1Traj L P ℓ p ω k) (L.layer s) / 2 else 0

noncomputable def epsf (k : ℕ) (s : St) (a : A) (ω : Tape St A K H) : ℝ :=
  min (1 / 2) (cY H p * cc L P ℓ p πs k s a ω / prk L P ℓ p k s a ω)

def Eset (k : ℕ) : Set (Tape St A K H) :=
  {ω | early (K := K) p k ∧ ω ∈ goodEvent K L P ℓ p k}

include hP hπs in
theorem cc_bounds (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) (k : ℕ) (s : St) (a : A)
    (ω : Tape St A K H) : 0 ≤ cc L P ℓ p πs k s a ω ∧ cc L P ℓ p πs k s a ω ≤ H / 2 := by
  have hπ : IsPolicy (alg1Policy L P ℓ p ω k) := expPolicy_isPolicy _ _
  unfold cc
  split_ifs with hk
  · have hL := lossToGo_bounds (ℓ k) (hℓ k hk) H (alg1Traj L P ℓ p ω k) (L.layer s)
    have h0 := occS_nonneg L P hP πs hπs s
    have h1 := occS_le_one L P hP πs hπs s
    have h2 := (hπ s).1 a
    have h3 := policy_le_one hπ s a
    have hx : occS L P πs s * alg1Policy L P ℓ p ω k s a ≤ 1 := by nlinarith
    have hx0 : 0 ≤ occS L P πs s * alg1Policy L P ℓ p ω k s a := mul_nonneg h0 h2
    constructor
    · have := mul_nonneg hx0 hL.1; linarith
    · have : occS L P πs s * alg1Policy L P ℓ p ω k s a *
          lossToGo (ℓ k) H (alg1Traj L P ℓ p ω k) (L.layer s) ≤ 1 * H :=
        mul_le_mul hx hL.2 hL.1 zero_le_one
      linarith
  · exact ⟨le_rfl, by positivity⟩

include hP in
theorem cc_meas (k : ℕ) (hm : ∃ m, m + 1 = H) (s : St) (a : A) :
    Measurable[tapeFilt St A K H (k + 1)] (cc L P ℓ p πs k s a) := by
  obtain ⟨m, hm⟩ := hm
  unfold cc
  split_ifs
  · exact ((measurable_const.mul ((pol_meas L P hP ℓ p k s a).mono
      (filt_mono L P hP ℓ p (Nat.le_succ k)) le_rfl)).mul (Lh_meas L P hP ℓ p k m hm s)).div_const _
  · exact measurable_const

include hP in
theorem Eset_meas (k : ℕ) (s : St) (a : A) :
    MeasurableSet[tapeFilt St A K H (k + 1)] ((fun k (_ : St) (_ : A) => Eset (K := K) L P ℓ p k) k s a) := by
  show MeasurableSet[tapeFilt St A K H (k + 1)] (Eset (K := K) L P ℓ p k)
  unfold Eset
  by_cases he : early (K := K) p k
  · simp only [he, true_and, Set.ofPred_mem_eq]
    exact filt_mono L P hP ℓ p (Nat.le_succ k) _ (goodEvent_meas L P hP ℓ p k)
  · simp only [he, false_and, Set.ofPred_false]
    exact @MeasurableSet.empty _ (tapeFilt St A K H (k + 1))

/-! ### identities on a fixed run -/

variable (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu)

include hM hν in
theorem wtvl (k m : ℕ) (hm : m + 1 = H) (hk : k < K) (s : St) (a : A) (ω : Tape St A K H) :
    wt L P ℓ p πs k s a ω * vl L ℓ k m s a (tr L P ℓ p k m ω) =
      if (runState L P ℓ p ω K).started k s a then
        cc L P ℓ p πs k s a ω / prk L P ℓ p k s a ω else 0 := by
  have hst := (Infra.run_invariants L P ℓ p hM hν ω).2.2.2.2.2.2.2.1 k s a hk
  rw [vl_tr L P ℓ p k m hm s a ω]
  unfold wt cc
  rw [if_pos hk]
  by_cases hv : alg1Traj L P ℓ p ω k (L.layer s) = (s, a)
  · by_cases hok : okS L P ℓ p k s a ω
    · have : (runState L P ℓ p ω K).started k s a := hst.2 ⟨hv, hok⟩
      rw [if_pos hok, if_pos hv, if_pos this]
      ring
    · have : ¬ (runState L P ℓ p ω K).started k s a := fun h => hok (hst.1 h).2
      rw [if_neg hok, if_neg this]; ring
  · have : ¬ (runState L P ℓ p ω K).started k s a := fun h => hv (hst.1 h).1
    rw [if_neg hv, if_neg this]; ring

include hM hν in
theorem qhat_eq (k : ℕ) (hk : k < K) (s : St) (a : A) (ω : Tape St A K H) :
    occS L P πs s * alg1Policy L P ℓ p ω k s a * alg1QHat L P ℓ p ω k s a =
      if (runState L P ℓ p ω K).started k s a then
        cc L P ℓ p πs k s a ω * (alg1WHat L P ℓ p ω k s a : ℝ) else 0 := by
  have hpc := (Infra.run_invariants L P ℓ p hM hν ω).2.2.2.2.2.2.1 k s a hk
  unfold alg1QHat cc
  rw [hpc, if_pos hk]
  split_ifs <;> ring

include hM hν in
/-- the attempts of one estimate, summed over the episodes -/
theorem att_sum (k : ℕ) (hk : k < K) (s : St) (a : A) (ω : Tape St A K H)
    (hG : ω ∈ goodEvent K L P ℓ p (K - 1)) (hA7 : ω ∈ eventA7 K L P ℓ p) (D : ℝ) :
    ∑ κ ∈ Finset.range K, (if (early (K := K) p k ∧ ω ∈ goodEvent K L P ℓ p k) ∧
        (runState L P ℓ p ω κ).active k s a then
        cc L P ℓ p πs k s a ω * ((if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) / D - 1)
        else 0) =
      if early (K := K) p k ∧ (runState L P ℓ p ω K).started k s a then
        cc L P ℓ p πs k s a ω / D - cc L P ℓ p πs k s a ω * (alg1WHat L P ℓ p ω k s a : ℝ)
      else 0 := by
  obtain ⟨ri1, -, ri3, ri4, ri5, -, -⟩ := Infra.run_invariants L P ℓ p hM hν ω
  by_cases he : early (K := K) p k
  swap
  · simp [he]
  have hGk : ω ∈ goodEvent K L P ℓ p k := fun j hj => hG j (by omega)
  simp only [he, hGk, true_and]
  have hek : k + 1 + p.M ≤ K := he
  by_cases hs : (runState L P ℓ p ω K).started k s a
  · rw [if_pos hs]
    set c := cc L P ℓ p πs k s a ω
    have h1 : ∀ κ ∈ Finset.range K, (if (runState L P ℓ p ω κ).active k s a then
        c * ((if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) / D - 1) else 0) =
        c / D * (if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) -
          (if (runState L P ℓ p ω κ).active k s a then c else 0) := by
      intro κ hκ
      have hκ' : κ < K := Finset.mem_range.1 hκ
      by_cases hact : (runState L P ℓ p ω κ).active k s a
      · rw [if_pos hact, if_pos hact]; ring
      · have hind : ¬ alg1Ind L P ℓ p ω k κ s a := fun h => hact (ri5 k κ s a hκ' h)
        rw [if_neg hact, if_neg hact, if_neg hind]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard1 := hA7.2 k s a hek hGk hs
    have hfil : (Finset.range K).filter (fun κ => (runState L P ℓ p ω κ).active k s a) =
        Finset.Ioc k (k + alg1WHat L P ℓ p ω k s a) := by
      ext κ
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨hκ, hact⟩
        have h1 := (ri1 κ k s a hact).1
        exact ⟨h1, ((ri3 κ k s a h1 hκ).1 hact).2⟩
      · rintro ⟨h1, h2⟩
        have hw := (ri4 k s a).1
        have hκ : κ < K := by omega
        exact ⟨hκ, (ri3 κ k s a h1 hκ).2 ⟨hs, h2⟩⟩
    rw [hcard1, hfil, Nat.card_Ioc]
    simp only [Nat.add_sub_cancel_left, Nat.cast_one, mul_one]
    ring
  · rw [if_neg hs]
    refine Finset.sum_eq_zero (fun κ hκ => ?_)
    have hκ' : κ < K := Finset.mem_range.1 hκ
    have hact : ¬ (runState L P ℓ p ω κ).active k s a := by
      intro hact
      have h1 := (ri1 κ k s a hact).1
      exact hs ((ri3 κ k s a h1 hκ').1 hact).1
    rw [if_neg hact]

end H

end IntroDelayAMDP.A9P


namespace IntroDelayAMDP.A9P

open MeasureTheory IntroDelayAMDP

open Classical

theorem eps_ineq (x ε c : ℝ) (hx : 0 ≤ x) (hε : 0 ≤ ε) (hεc : ε ≤ c * x) :
    x - c * x ^ 2 ≤ x / (1 + ε) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : ε * x ≤ c * x * x := mul_le_mul_of_nonneg_right hεc hx
  have h2 : 0 ≤ ε * (c * x ^ 2) := by
    have : 0 ≤ c * x ^ 2 := by nlinarith
    exact mul_nonneg hε this
  nlinarith

section I
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (πs : St → A → ℝ) (hπs : IsPolicy πs)
    (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu)

include hP hπs in
theorem Vk_nonneg (k : ℕ) (ω : Tape St A K H) : 0 ≤ Vk L P ℓ p πs k ω := by
  have hπ : IsPolicy (alg1Policy L P ℓ p ω k) := expPolicy_isPolicy _ _
  unfold Vk
  refine mul_nonneg (ie_nonneg L P ℓ p k ω) (Finset.sum_nonneg (fun s _ =>
    Finset.sum_nonneg (fun a _ => ?_)))
  split_ifs
  · exact div_nonneg (mul_nonneg (occS_nonneg L P hP πs hπs s) ((hπ s).1 a))
      (occ_nonneg L P hP _ hπ s a)
  · exact le_rfl

/-- the attempt expression of one estimate at one episode -/
noncomputable def attT (k : ℕ) (s : St) (a : A) (κ : ℕ) (ω : Tape St A K H) : ℝ :=
  if (early (K := K) p k ∧ ω ∈ goodEvent K L P ℓ p k) ∧ (runState L P ℓ p ω κ).active k s a then
    cc L P ℓ p πs k s a ω * ((if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0) /
      ((1 + epsf L P ℓ p πs k s a ω) * prk L P ℓ p k s a ω) - 1) else 0

include hP hπs hM hν in
theorem Tk_le (hγ : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (hθ : 0 < p.theta)
    (hγe : p.gamma = p.eta * (H : ℝ) ^ 2) (hcY : 0 ≤ cY H p)
    (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (k m : ℕ) (hm : m + 1 = H) (hk : k < K) (ω : Tape St A K H)
    (hG : ω ∈ goodEvent K L P ℓ p (K - 1)) (hA7 : ω ∈ eventA7 K L P ℓ p) :
    ∑ s, ∑ a, occS L P πs s * alg1Policy L P ℓ p ω k s a *
        (qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a - alg1QHat L P ℓ p ω k s a) ≤
      (if early (K := K) p k then 0 else (H : ℝ) ^ 2) + mX L P ℓ p πs k m ω -
        Fx L P ℓ p πs k m ω (tr L P ℓ p k m ω) + Fy L P ℓ p πs k m ω (tr L P ℓ p k m ω) +
        ∑ s, ∑ a, ∑ κ ∈ Finset.range K, attT L P ℓ p πs k s a κ ω +
        ∑ s, occS L P πs s * bonus2 p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s +
        2 * p.eta * (H : ℝ) ^ 3 * Vk L P ℓ p πs k ω := by
  have hπ : IsPolicy (alg1Policy L P ℓ p ω k) := expPolicy_isPolicy _ _
  have hℓk := hℓ k hk
  have hT : ∑ s, ∑ a, occS L P πs s * alg1Policy L P ℓ p ω k s a *
        (qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a - alg1QHat L P ℓ p ω k s a) =
      ∑ s, ∑ a, (occS L P πs s * alg1Policy L P ℓ p ω k s a *
        qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a -
        (if (runState L P ℓ p ω K).started k s a then
          cc L P ℓ p πs k s a ω * (alg1WHat L P ℓ p ω k s a : ℝ) else 0)) := by
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun a _ => ?_))
    rw [← qhat_eq L P ℓ p πs hM hν k hk s a ω]; ring
  have hAtt : ∑ s, ∑ a, ∑ κ ∈ Finset.range K, attT L P ℓ p πs k s a κ ω =
      ∑ s, ∑ a, (if early (K := K) p k ∧ (runState L P ℓ p ω K).started k s a then
        cc L P ℓ p πs k s a ω / ((1 + epsf L P ℓ p πs k s a ω) * prk L P ℓ p k s a ω) -
          cc L P ℓ p πs k s a ω * (alg1WHat L P ℓ p ω k s a : ℝ) else 0) := by
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun a _ => ?_))
    exact att_sum L P ℓ p πs hM hν k hk s a ω hG hA7 _
  have hB : ∑ s, occS L P πs s * bonus2 p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s =
      ∑ s, ∑ a, occS L P πs s * ((H : ℝ) * (alg1Policy L P ℓ p ω k s a *
          (if alg1QLow L P ℓ p ω k s a < p.theta then 1 else 0))) := by
    refine Finset.sum_congr rfl (fun s _ => ?_)
    unfold bonus2
    rw [Finset.mul_sum, Finset.mul_sum]
  by_cases he : early (K := K) p k
  · have hGk : ω ∈ goodEvent K L P ℓ p k := fun j hj => hG j (by omega)
    have hie : ie L P ℓ p k ω = 1 := by unfold ie; rw [if_pos ⟨he, hGk⟩]
    have hunf := hA7.1 k hk hGk
    have hX : Fx L P ℓ p πs k m ω (tr L P ℓ p k m ω) =
        ∑ s, ∑ a, (if (runState L P ℓ p ω K).started k s a then
          cc L P ℓ p πs k s a ω / prk L P ℓ p k s a ω else 0) := by
      unfold Fx; rw [hie, one_mul]
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun a _ => ?_))
      exact wtvl L P ℓ p πs hM hν k m hm hk s a ω
    have hY : Fy L P ℓ p πs k m ω (tr L P ℓ p k m ω) =
        ∑ s, ∑ a, cY H p * (if (runState L P ℓ p ω K).started k s a then
          (cc L P ℓ p πs k s a ω / prk L P ℓ p k s a ω) ^ 2 else 0) := by
      unfold Fy; rw [hie, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [wtvl L P ℓ p πs hM hν k m hm hk s a ω]
      split_ifs <;> simp
    have hmX : mX L P ℓ p πs k m ω = ∑ s, ∑ a, wt L P ℓ p πs k s a ω *
        (occ L P (alg1Policy L P ℓ p ω k) s a * qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a) := by
      unfold mX
      rw [sum_Fx L P hP ℓ p πs hπs hγ hγ1 k m hm ω, hie, one_mul]
    have hV : 2 * p.eta * (H : ℝ) ^ 3 * Vk L P ℓ p πs k ω =
        ∑ s, ∑ a, 2 * p.eta * (H : ℝ) ^ 3 * (if okS L P ℓ p k s a ω then
          occS L P πs s * alg1Policy L P ℓ p ω k s a / occ L P (alg1Policy L P ℓ p ω k) s a
          else 0) := by
      unfold Vk; rw [hie, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.mul_sum]
    rw [hT, hAtt, hB, hX, hY, hmX, hV, if_pos he, zero_add]
    simp only [he, true_and]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun a _ => ?_))
    have h1 := pair_le L P hP ℓ p πs hπs hγ hγ1 hθ hγe k hℓk ω hie hunf s a
    have hpr := prk_ge L P hP ℓ p hγ.le hγ1 k s a ω
    have hprpos : 0 < prk L P ℓ p k s a ω := lt_of_lt_of_le hγ hpr.1
    have hc := cc_bounds L P hP ℓ p πs hπs hℓ k s a ω
    have hx0 : 0 ≤ cc L P ℓ p πs k s a ω / prk L P ℓ p k s a ω := div_nonneg hc.1 hprpos.le
    have hε0 : 0 ≤ epsf L P ℓ p πs k s a ω := by
      unfold epsf
      exact le_min (by norm_num) (div_nonneg (mul_nonneg hcY hc.1) hprpos.le)
    have hεc : epsf L P ℓ p πs k s a ω ≤
        cY H p * (cc L P ℓ p πs k s a ω / prk L P ℓ p k s a ω) := by
      unfold epsf; rw [← mul_div_assoc]; exact min_le_right _ _
    have h2 := eps_ineq _ _ _ hx0 hε0 hεc
    have h3 : cc L P ℓ p πs k s a ω / ((1 + epsf L P ℓ p πs k s a ω) * prk L P ℓ p k s a ω) =
        cc L P ℓ p πs k s a ω / prk L P ℓ p k s a ω / (1 + epsf L P ℓ p πs k s a ω) := by
      rw [div_div, mul_comm]
    rw [h3]
    by_cases hs : (runState L P ℓ p ω K).started k s a
    · simp only [hs, ↓reduceIte]; linarith
    · simp only [hs, ↓reduceIte]; linarith
  · have hie : ie L P ℓ p k ω = 0 := by unfold ie; rw [if_neg (fun h => he h.1)]
    have hX : Fx L P ℓ p πs k m ω (tr L P ℓ p k m ω) = 0 := by unfold Fx; rw [hie, zero_mul]
    have hY : Fy L P ℓ p πs k m ω (tr L P ℓ p k m ω) = 0 := by unfold Fy; rw [hie]; simp
    have hmX : mX L P ℓ p πs k m ω = 0 := by
      unfold mX; refine Finset.sum_eq_zero (fun t _ => ?_); unfold Fx; rw [hie]; simp
    have hV : Vk L P ℓ p πs k ω = 0 := by unfold Vk; rw [hie, zero_mul]
    rw [hAtt, hX, hY, hmX, hV, if_neg he]
    simp only [he, false_and, if_false, Finset.sum_const_zero]
    have hB0 : 0 ≤ ∑ s, occS L P πs s *
        bonus2 p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s := by
      refine Finset.sum_nonneg (fun s _ => mul_nonneg (occS_nonneg L P hP πs hπs s) ?_)
      unfold bonus2
      refine mul_nonneg (Nat.cast_nonneg H) (Finset.sum_nonneg (fun a _ =>
        mul_nonneg ((hπ s).1 a) ?_))
      split_ifs <;> norm_num
    have hle : ∑ s, ∑ a, occS L P πs s * alg1Policy L P ℓ p ω k s a *
        (qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a - alg1QHat L P ℓ p ω k s a) ≤ (H : ℝ) ^ 2 := by
      calc ∑ s, ∑ a, occS L P πs s * alg1Policy L P ℓ p ω k s a *
            (qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a - alg1QHat L P ℓ p ω k s a)
          ≤ ∑ s, ∑ a, occS L P πs s * alg1Policy L P ℓ p ω k s a * (H : ℝ) := by
            refine Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun a _ => ?_))
            have hq := qhat_eq L P ℓ p πs hM hν k hk s a ω
            have hQ := qFun_bounds L P hP _ hπ (ℓ k) hℓk s a
            have hc := cc_bounds L P hP ℓ p πs hπs hℓ k s a ω
            have hq0 : 0 ≤ occS L P πs s * alg1Policy L P ℓ p ω k s a *
                alg1QHat L P ℓ p ω k s a := by
              rw [hq]; split_ifs
              · exact mul_nonneg hc.1 (Nat.cast_nonneg _)
              · exact le_rfl
            have hx0 : 0 ≤ occS L P πs s * alg1Policy L P ℓ p ω k s a :=
              mul_nonneg (occS_nonneg L P hP πs hπs s) ((hπ s).1 a)
            have : occS L P πs s * alg1Policy L P ℓ p ω k s a *
                qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a ≤
                occS L P πs s * alg1Policy L P ℓ p ω k s a * H :=
              mul_le_mul_of_nonneg_left hQ.2 hx0
            nlinarith
        _ = (H : ℝ) * ∑ s, occS L P πs s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun s _ => ?_)
            have : ∑ a, occS L P πs s * alg1Policy L P ℓ p ω k s a * (H : ℝ) =
                occS L P πs s * (H : ℝ) * ∑ a, alg1Policy L P ℓ p ω k s a := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun a _ => ?_); ring
            rw [this, (hπ s).2]; ring
        _ ≤ (H : ℝ) * H := by
            gcongr
            exact occS_sum_le L P hP πs hπs
        _ = (H : ℝ) ^ 2 := by ring
    linarith

theorem late_card (K M : ℕ) :
    (((Finset.range K).filter (fun k => ¬ k + 1 + M ≤ K)).card : ℝ) ≤ M + 1 := by
  have h : (Finset.range K).filter (fun k => ¬ k + 1 + M ≤ K) ⊆ Finset.Ico (K - (M + 1)) K := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_Ico]
    omega
  have h2 := Finset.card_le_card h
  rw [Nat.card_Ico] at h2
  have : K - (K - (M + 1)) ≤ M + 1 := by omega
  exact_mod_cast le_trans h2 this

include hP hπs hM hν in
theorem core_bound (hγ : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (hθ : 0 < p.theta)
    (hγe : p.gamma = p.eta * (H : ℝ) ^ 2) (hcY : 0 ≤ cY H p) (hη : 0 < p.eta)
    (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1)
    (m : ℕ) (hm : m + 1 = H) (ω : Tape St A K H)
    (hG : ω ∈ goodEvent K L P ℓ p (K - 1)) (hA7 : ω ∈ eventA7 K L P ℓ p)
    (Λ Rt e1 : ℝ) (he1 : 0 ≤ e1)
    (hcoef : 5 / 2 * p.eta * (H : ℝ) ^ 3 + e1 * (cY H p * (H : ℝ) ^ 2) ≤
      1 / 2 * p.c1 * p.eta * (H : ℝ) ^ 3)
    (h1 : ∑ κ ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ s, ∑ a, attT L P ℓ p πs k s a κ ω ≤ Λ)
    (h2 : ∑ k ∈ Finset.range K, mX L P ℓ p πs k m ω -
        p.eta / 2 * ∑ k ∈ Finset.range K, mX2 L P ℓ p πs k m ω - Λ ≤
        ∑ k ∈ Finset.range K, Fx L P ℓ p πs k m ω (tr L P ℓ p k m ω))
    (h3 : ∑ k ∈ Finset.range K, Fy L P ℓ p πs k m ω (tr L P ℓ p k m ω) ≤
        e1 * ∑ k ∈ Finset.range K, mY L P ℓ p πs k m ω + Rt) :
    bias1 L P ℓ p ω πs ≤
      ∑ k ∈ Finset.range K, ∑ s, occS L P πs s *
          (bonus2 p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s +
            1 / 2 * bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s)
        + (((p.M : ℝ) + 1) * (H : ℝ) ^ 2 + 2 * Λ + Rt) := by
  set W : ℕ → ℝ := fun k => ∑ s, occS L P πs s * ∑ a, alg1Policy L P ℓ p ω k s a *
      (if p.theta ≤ alg1QLow L P ℓ p ω k s a then 1 / alg1QLow L P ℓ p ω k s a else 0) with hW
  set B2 : ℕ → ℝ := fun k => ∑ s, occS L P πs s *
      bonus2 p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s with hB2
  have hRHS : ∑ k ∈ Finset.range K, ∑ s, occS L P πs s *
          (bonus2 p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s +
            1 / 2 * bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s) =
      ∑ k ∈ Finset.range K, B2 k + 1 / 2 * (p.c1 * p.eta * (H : ℝ) ^ 3) *
        ∑ k ∈ Finset.range K, W k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hB2, hW]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    unfold bonus1
    ring
  have hbias : bias1 L P ℓ p ω πs = ∑ k ∈ Finset.range K, ∑ s, ∑ a,
      occS L P πs s * alg1Policy L P ℓ p ω k s a *
        (qFun L P (ℓ k) (alg1Policy L P ℓ p ω k) s a - alg1QHat L P ℓ p ω k s a) := rfl
  have hsw : ∑ κ ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ s, ∑ a, attT L P ℓ p πs k s a κ ω =
      ∑ k ∈ Finset.range K, ∑ s, ∑ a, ∑ κ ∈ Finset.range K, attT L P ℓ p πs k s a κ ω := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.sum_comm]
  have hstep := Finset.sum_le_sum (s := Finset.range K) (fun k hk =>
    Tk_le L P hP ℓ p πs hπs hM hν hγ hγ1 hθ hγe hcY hℓ k m hm (Finset.mem_range.1 hk) ω hG hA7)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hstep
  rw [← hsw, ← hbias] at hstep
  have hlate : ∑ k ∈ Finset.range K, (if early (K := K) p k then 0 else (H : ℝ) ^ 2) ≤
      ((p.M : ℝ) + 1) * (H : ℝ) ^ 2 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hsub : (Finset.range K).filter (fun x => ¬ early (K := K) p x) ⊆
        Finset.Ico (K - (p.M + 1)) K := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      have hk2 := hk.2
      unfold early at hk2
      rw [Finset.mem_Ico]
      omega
    have hc2 := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hc2
    have hc3 : K - (K - (p.M + 1)) ≤ p.M + 1 := by omega
    have hc : (((Finset.range K).filter (fun x => ¬ early (K := K) p x)).card : ℝ) ≤ p.M + 1 := by
      exact_mod_cast le_trans hc2 hc3
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hX2 : ∑ k ∈ Finset.range K, mX2 L P ℓ p πs k m ω ≤
      (H : ℝ) ^ 3 * ∑ k ∈ Finset.range K, Vk L P ℓ p πs k ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk => mX2_le L P hP ℓ p πs hπs hγ hγ1 hθ k m hm
      (hℓ k (Finset.mem_range.1 hk)) ω)
  have hY2 : ∑ k ∈ Finset.range K, mY L P ℓ p πs k m ω ≤
      cY H p * (H : ℝ) ^ 2 * ∑ k ∈ Finset.range K, Vk L P ℓ p πs k ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk => mY_le L P hP ℓ p πs hπs hγ hγ1 hθ hcY k m hm
      (hℓ k (Finset.mem_range.1 hk)) ω)
  have hVW : ∑ k ∈ Finset.range K, Vk L P ℓ p πs k ω ≤ ∑ k ∈ Finset.range K, W k :=
    Finset.sum_le_sum (fun k _ => Vk_le L P hP ℓ p πs hπs hθ k ω)
  have hV0 : 0 ≤ ∑ k ∈ Finset.range K, Vk L P ℓ p πs k ω :=
    Finset.sum_nonneg (fun k _ => Vk_nonneg L P hP ℓ p πs hπs k ω)
  rw [hRHS]
  have hH3 : 0 ≤ (H : ℝ) ^ 3 := by positivity
  set SV := ∑ k ∈ Finset.range K, Vk L P ℓ p πs k ω
  set SW := ∑ k ∈ Finset.range K, W k
  have hA : p.eta / 2 * ∑ k ∈ Finset.range K, mX2 L P ℓ p πs k m ω ≤
      p.eta / 2 * ((H : ℝ) ^ 3 * SV) := mul_le_mul_of_nonneg_left hX2 (by positivity)
  have hB : e1 * ∑ k ∈ Finset.range K, mY L P ℓ p πs k m ω ≤ e1 * (cY H p * (H : ℝ) ^ 2 * SV) :=
    mul_le_mul_of_nonneg_left hY2 he1
  have hC : (5 / 2 * p.eta * (H : ℝ) ^ 3 + e1 * (cY H p * (H : ℝ) ^ 2)) * SV ≤
      (1 / 2 * p.c1 * p.eta * (H : ℝ) ^ 3) * SW := by
    calc (5 / 2 * p.eta * (H : ℝ) ^ 3 + e1 * (cY H p * (H : ℝ) ^ 2)) * SV
        ≤ (1 / 2 * p.c1 * p.eta * (H : ℝ) ^ 3) * SV := mul_le_mul_of_nonneg_right hcoef hV0
      _ ≤ (1 / 2 * p.c1 * p.eta * (H : ℝ) ^ 3) * SW := by
          apply mul_le_mul_of_nonneg_left hVW
          have := le_trans hV0 hVW
          have hc0 : 0 ≤ 5 / 2 * p.eta * (H : ℝ) ^ 3 + e1 * (cY H p * (H : ℝ) ^ 2) := by
            positivity
          linarith
  have e3 : 1 / 2 * (p.c1 * p.eta * (H : ℝ) ^ 3) * SW = (1 / 2 * p.c1 * p.eta * (H : ℝ) ^ 3) * SW := by
    ring
  nlinarith

end I

end IntroDelayAMDP.A9P


namespace IntroDelayAMDP.A9P

open MeasureTheory IntroDelayAMDP

open Classical

attribute [local instance] tape_prob

theorem sum_Icc_shift (f : ℕ → ℝ) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, f j = ∑ k ∈ Finset.range K, f (k + 1) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

section B
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) (πs : St → A → ℝ) (hπs : IsPolicy πs)

include hP hπs in
theorem Fx_B (hγ : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (hθ : 0 < p.theta)
    (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) (n m : ℕ) (hm : m + 1 = H)
    (ω : Tape St A K H) (t : Fin (m + 1) → St × A) :
    0 ≤ Fx L P ℓ p πs n m ω t ∧ Fx L P ℓ p πs n m ω t ≤ H * (H / p.theta) := by
  by_cases hn : n < K
  · have h := Fx_bounds L P hP ℓ p πs hπs hγ hγ1 hθ n m hm (hℓ n hn) ω
      (suppOK_all L P hP ℓ p n ω) t
    exact ⟨h.1, h.2.1⟩
  · rw [Fx_zero L P ℓ p πs (by omega) ω t]
    exact ⟨le_rfl, by positivity⟩

include hP hπs in
theorem Fy_B (hγ : 0 < p.gamma) (hγ1 : p.gamma ≤ 1) (hθ : 0 < p.theta) (hcY : 0 ≤ cY H p)
    (hℓ : ∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) (n m : ℕ) (hm : m + 1 = H)
    (ω : Tape St A K H) (t : Fin (m + 1) → St × A) :
    0 ≤ Fy L P ℓ p πs n m ω t ∧ Fy L P ℓ p πs n m ω t ≤ cY H p * (H * (H / p.theta) ^ 2) := by
  by_cases hn : n < K
  · exact Fy_bounds L P hP ℓ p πs hπs hγ hγ1 hθ hcY n m hm (hℓ n hn) ω
      (suppOK_all L P hP ℓ p n ω) t
  · rw [Fy_zero L P ℓ p πs (by omega) ω t]
    exact ⟨le_rfl, by positivity⟩

include hP in
theorem mY_meas (n m : ℕ) : Measurable[tapeFilt St A K H n] (mY L P ℓ p πs n m) := by
  unfold mY
  exact Finset.measurable_sum _ (fun t _ =>
    (trajProb_meas L P hP ℓ p n t).mul (Fy_meas L P hP ℓ p πs n m t))

end B

theorem main_A9 :
    ∃ C₀ : ℝ, ∀ C ≥ C₀, ∃ c > (0 : ℝ),
      ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      ∀ πstar : St → A → ℝ, IsPolicy πstar →
      let p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ
      tapeMeasure St A K H (goodEvent K L P ℓ p (K - 1) ∩ eventA7 K L P ℓ p ∩
        {ω | ∑ k ∈ Finset.range K, ∑ s, occS L P πstar s *
            (bonus2 p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s +
              1 / 2 * bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s)
            + c * p.iota / p.eta < bias1 L P ℓ p ω πstar}) ≤ ENNReal.ofReal (3 * δ / 32) := by
  obtain ⟨C₁, hC₁⟩ := Aux.A9.attempt_conc
  refine ⟨max C₁ 40, fun C hC => ⟨20, by norm_num, ?_⟩⟩
  intro St A _ _ _ _ H K L P hP ℓ hℓ δ hδ hδ1 hK πs hπs
  intro p
  have hC40 : 40 ≤ C := le_trans (le_max_right _ _) hC
  have hC1 : C₁ ≤ C := le_trans (le_max_left _ _) hC
  have hH : 1 ≤ H := by have := L.layer_lt L.s0; omega
  have hS : 1 ≤ Fintype.card St := Fintype.card_pos_iff.2 ⟨L.s0⟩
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  have PF := paramFacts C hC40 _ _ H K hS hA hH hK δ hδ hδ1
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = H := ⟨H - 1, by omega⟩
  have hγ : 0 < p.gamma := PF.gamma_pos
  have hγ1 : p.gamma ≤ 1 := PF.gamma_le
  have hθ : 0 < p.theta := PF.theta_pos
  have hγe : p.gamma = p.eta * (H : ℝ) ^ 2 := PF.gamma_eq
  have hη : 0 < p.eta := PF.eta_pos
  have hν10 : 10 ≤ p.nu := PF.nu_ge
  have hι1 : 1 ≤ p.iota := PF.iota_ge
  have hν0 : 0 ≤ p.nu := by linarith
  have hMp : 1 ≤ p.M := PF.M_ge
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hcY : 0 ≤ cY H p := by unfold cY; positivity
  have hcYdef : cY H p = (1 + 4 * (p.nu + 1) * H) * p.eta := rfl
  have hP1 : cY H p * H ≤ p.theta / 2 :=
    arith_P1 C p.iota p.nu p.eta H p.theta (cY H p) hC40 hι1 hν10 hη hH' PF.theta_eq hcYdef
  have hP2 := arith_P2 C p.nu p.eta H (cY H p) hC40 hν10 hη hH' hcYdef
  have hP3 := arith_P3 C p.iota p.nu p.eta H p.theta (cY H p) hC40 hι1 hν10 hη hH' PF.theta_eq hcYdef
  have hP4 := arith_P4 C p.iota p.nu p.eta H p.theta p.M hC40 hι1 hν10 hη hH' PF.eta_le
    PF.theta_eq PF.M_le
  have hlog := PF.log_le
  have hδ' : 0 < δ / 32 := by positivity
  have hδ'1 : δ / 32 < 1 := by linarith
  have hlogeq : Real.log (1 / (δ / 32)) = Real.log (32 / δ) := by rw [one_div_div]
  have hlog0 : 0 ≤ Real.log (32 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  set μ := tapeMeasure St A K H with hμ
  set ℱ := filt (K := K) L P ℓ p hP with hℱ
  -- ### the attempt bound (Lemma A.8 (ii) for Algorithm 1)
  have hAC := hC₁ C hC1 St A H K L P hP ℓ hℓ δ hδ hδ1 hK
  have hEm : ∀ k (s : St) (a : A), MeasurableSet[tapeFilt St A K H (k + 1)]
      ((fun k (_ : St) (_ : A) => Eset (K := K) L P ℓ p k) k s a) :=
    fun k s a => Eset_meas L P hP ℓ p k s a
  have hεm : ∀ k (s : St) (a : A), Measurable[tapeFilt St A K H (k + 1)] (epsf L P ℓ p πs k s a) := by
    intro k s a
    unfold epsf
    exact measurable_const.min ((measurable_const.mul (cc_meas L P hP ℓ p πs k ⟨m, hm⟩ s a)).div
      ((prk_meas L P hP ℓ p k s a).mono (filt_mono L P hP ℓ p (Nat.le_succ k)) le_rfl))
  have hε01 : ∀ k (s : St) (a : A) (ω : Tape St A K H),
      0 ≤ epsf L P ℓ p πs k s a ω ∧ epsf L P ℓ p πs k s a ω ≤ 1 / 2 := by
    intro k s a ω
    have hc := cc_bounds L P hP ℓ p πs hπs hℓ k s a ω
    have hpr := prk_ge L P hP ℓ p hγ.le hγ1 k s a ω
    have hprpos : 0 < prk L P ℓ p k s a ω := lt_of_lt_of_le hγ hpr.1
    unfold epsf
    exact ⟨le_min (by norm_num) (div_nonneg (mul_nonneg hcY hc.1) hprpos.le), min_le_left _ _⟩
  have hcm : ∀ k (s : St) (a : A) κ, k < κ →
      Measurable[tapeFilt St A K H κ] ((fun k s a (_ : ℕ) => cc L P ℓ p πs k s a) k s a κ) := by
    intro k s a κ hkκ
    exact (cc_meas L P hP ℓ p πs k ⟨m, hm⟩ s a).mono (filt_mono L P hP ℓ p hkκ) le_rfl
  have hc0 : ∀ k (s : St) (a : A) (κ : ℕ) (ω : Tape St A K H),
      0 ≤ (fun k s a (_ : ℕ) => cc L P ℓ p πs k s a) k s a κ ω :=
    fun k s a κ ω => (cc_bounds L P hP ℓ p πs hπs hℓ k s a ω).1
  have hatt0 := (hAC (fun k _ _ => Eset (K := K) L P ℓ p k) hEm (epsf L P ℓ p πs) hεm hε01
    (fun k s a _ => cc L P ℓ p πs k s a) hcm hc0 p.eta (δ / 32) hη hδ' hδ'1).2 (by
      intro k s a κ ω hκ hω
      obtain ⟨⟨he, hGk⟩, hact⟩ := hω
      obtain ⟨ri1, -, ri3, -, -, -, -, ri8, -⟩ := Infra.run_invariants L P ℓ p hMp hν0 ω
      have hk : k < K := early_lt p he
      have hkκ := (ri1 κ k s a hact).1
      have hst := ((ri3 κ k s a hkκ hκ).1 hact).1
      have hlow := ((ri8 k s a hk).1 hst).2.1
      have hq := qLow_le_occ L P hP ℓ p k ω hGk s a
      have hpr := prk_ge L P hP ℓ p hγ.le hγ1 k s a ω
      have hprpos : 0 < prk L P ℓ p k s a ω := lt_of_lt_of_le hγ hpr.1
      have hc := cc_bounds L P hP ℓ p πs hπs hℓ k s a ω
      have hx : cY H p * cc L P ℓ p πs k s a ω / prk L P ℓ p k s a ω ≤ 1 / 2 := by
        rw [div_le_iff₀ hprpos]
        have : cY H p * cc L P ℓ p πs k s a ω ≤ cY H p * (H / 2) :=
          mul_le_mul_of_nonneg_left hc.2 hcY
        have h2 : p.theta / 2 ≤ prk L P ℓ p k s a ω := by linarith [hpr.2]
        nlinarith
      show (1 + 4 * (p.nu + 1) * (H : ℝ)) * p.eta * cc L P ℓ p πs k s a ω ≤
        epsf L P ℓ p πs k s a ω * prk L P ℓ p k s a ω
      have he' : epsf L P ℓ p πs k s a ω = cY H p * cc L P ℓ p πs k s a ω / prk L P ℓ p k s a ω := by
        unfold epsf; exact min_eq_right hx
      rw [he', div_mul_cancel₀ _ hprpos.ne', hcYdef])
  have hatt : μ {ω | Real.log (1 / (δ / 32)) / p.eta <
      ∑ κ ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ s, ∑ a, attT L P ℓ p πs k s a κ ω}
      ≤ ENNReal.ofReal (δ / 32) := by
    refine le_trans (le_of_eq ?_) hatt0
    congr 1; ext ω
    simp only [Set.mem_setOf_eq]
    refine iff_of_eq (congrArg _ ?_)
    refine Finset.sum_congr rfl (fun κ _ => Finset.sum_congr rfl (fun k _ =>
      Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun a _ => ?_))))
    rw [attT]
    exact if_congr (by simp only [Eset, Set.mem_setOf_eq]; exact Iff.rfl) rfl rfl
  -- ### Lemma D.2 for the estimates `X_k`
  set X' : ℕ → Tape St A K H → ℝ := fun j ω =>
    if j = 0 then 0 else Fx L P ℓ p πs (j - 1) m ω (tr L P ℓ p (j - 1) m ω) with hX'
  have hX's : ∀ n, X' (n + 1) = fun ω => Fx L P ℓ p πs n m ω (tr L P ℓ p n m ω) := by
    intro n; funext ω; simp [hX']
  -- ### Lemma D.2 for the estimates `X_k`
  have hB : 0 ≤ (H : ℝ) * (H / p.theta) := by positivity
  set X' : ℕ → Tape St A K H → ℝ := fun j ω =>
    if j = 0 then 0 else Fx L P ℓ p πs (j - 1) m ω (tr L P ℓ p (j - 1) m ω) with hX'
  have hX's : ∀ n, X' (n + 1) = fun ω => Fx L P ℓ p πs n m ω (tr L P ℓ p n m ω) := by
    intro n; funext ω; simp [hX']
  have hX'0 : X' 0 = fun _ => 0 := by funext ω; simp [hX']
  have hX'm : ∀ n, Measurable[tapeFilt St A K H (n + 1)] (X' (n + 1)) := by
    intro n; rw [hX's n]
    exact eval_traj_meas L P hP ℓ p n m (Fx L P ℓ p πs n m) (fun t => Fx_meas L P hP ℓ p πs n m t)
  have hXa : Adapted ℱ X' := by
    intro j
    cases j with
    | zero => rw [hX'0]; exact measurable_const
    | succ n => exact hX'm n
  have hX0 : ∀ j ω, 0 ≤ X' j ω := by
    intro j ω
    cases j with
    | zero => rw [hX'0]
    | succ n => rw [hX's n]; exact (Fx_B L P hP ℓ p πs hπs hγ hγ1 hθ hℓ n m hm ω _).1
  have hX2 : ∀ j, MemLp (X' j) 2 μ := by
    intro j
    cases j with
    | zero => rw [hX'0]; exact memLp_const 0
    | succ n =>
      refine MemLp.of_bound ((hX'm n).mono (filt_le L P hP ℓ p (n + 1)) le_rfl).aestronglyMeasurable
        (H * (H / p.theta)) (ae_of_all _ (fun ω => ?_))
      have hb := Fx_B L P hP ℓ p πs hπs hγ hγ1 hθ hℓ n m hm ω (tr L P ℓ p n m ω)
      rw [hX's n, Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
  have hD2 := lemma_D_2 μ ℱ X' K hXa hX0 hX2 p.eta (δ / 32) hη hδ' hδ'1
  -- ### Lemma D.1 for the squared terms `Y_k`
  set R : ℝ := cY H p * (H * (H / p.theta) ^ 2) with hR
  have hR0 : 0 ≤ R := by positivity
  set Y' : ℕ → Tape St A K H → ℝ := fun j ω =>
    if j = 0 then 0 else Fy L P ℓ p πs (j - 1) m ω (tr L P ℓ p (j - 1) m ω) with hY'
  set m' : ℕ → Tape St A K H → ℝ := fun j ω =>
    if j = 0 then 0 else mY L P ℓ p πs (j - 1) m ω with hm'
  have hY's : ∀ n, Y' (n + 1) = fun ω => Fy L P ℓ p πs n m ω (tr L P ℓ p n m ω) := by
    intro n; funext ω; simp [hY']
  have hY'0 : Y' 0 = fun _ => 0 := by funext ω; simp [hY']
  have hm's : ∀ n, m' (n + 1) = mY L P ℓ p πs n m := by
    intro n; funext ω; simp [hm']
  have hYa : Adapted ℱ Y' := by
    intro j
    cases j with
    | zero => rw [hY'0]; exact measurable_const
    | succ n =>
      rw [hY's n]
      exact (eval_traj_meas L P hP ℓ p n m (Fy L P ℓ p πs n m)
        (fun t => Fy_meas L P hP ℓ p πs n m t))
  have hY : ∀ k ω, 0 ≤ Y' k ω ∧ Y' k ω ≤ R := by
    intro j ω
    cases j with
    | zero => rw [hY'0]; exact ⟨le_rfl, hR0⟩
    | succ n => rw [hY's n]; exact Fy_B L P hP ℓ p πs hπs hγ hγ1 hθ hcY hℓ n m hm ω _
  have hmm : ∀ k, 1 ≤ k → Measurable[ℱ (k - 1)] (m' k) := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [hm's n, Nat.add_sub_cancel]
    exact mY_meas L P hP ℓ p πs n m
  have hmY : ∀ k, 1 ≤ k → μ[Y' k | ℱ (k - 1)] ≤ᵐ[μ] m' k := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [hm's n, Nat.add_sub_cancel, hY's n]
    refine (condExp_gen L P hP ℓ p n m hm (Fy L P ℓ p πs n m)
      (fun t => Fy_meas L P hP ℓ p πs n m t) ⟨R, fun ω t => ?_⟩
      (fun hn ω t => Fy_zero L P ℓ p πs hn ω t)).le
    have hb := Fy_B L P hP ℓ p πs hπs hγ hγ1 hθ hcY hℓ n m hm ω t
    rw [abs_of_nonneg hb.1]; exact hb.2
  have hD1 := lemma_D_1 μ ℱ Y' m' R K hYa hY hmm hmY (δ / 32) hδ' hδ'1
  -- ### the conditional means of `X_k`, `X_k²`
  have hae : ∀ᵐ ω ∂μ, ∀ n, μ[X' (n + 1) | ℱ n] ω = mX L P ℓ p πs n m ω ∧
      μ[(fun ω' => X' (n + 1) ω' ^ 2) | ℱ n] ω = mX2 L P ℓ p πs n m ω := by
    rw [ae_all_iff]
    intro n
    have e1 := condExp_gen L P hP ℓ p n m hm (Fx L P ℓ p πs n m)
      (fun t => Fx_meas L P hP ℓ p πs n m t) ⟨H * (H / p.theta), fun ω t => by
        have hb := Fx_B L P hP ℓ p πs hπs hγ hγ1 hθ hℓ n m hm ω t
        rw [abs_of_nonneg hb.1]; exact hb.2⟩
      (fun hn ω t => Fx_zero L P ℓ p πs hn ω t)
    have e2 := condExp_gen L P hP ℓ p n m hm (fun ω t => Fx L P ℓ p πs n m ω t ^ 2)
      (fun t => (Fx_meas L P hP ℓ p πs n m t).pow_const 2) ⟨(H * (H / p.theta)) ^ 2, fun ω t => by
        have hb := Fx_B L P hP ℓ p πs hπs hγ hγ1 hθ hℓ n m hm ω t
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ hb.1 hb.2 2⟩
      (fun hn ω t => by rw [Fx_zero L P ℓ p πs hn ω t]; ring)
    rw [hX's n]
    filter_upwards [e1, e2] with ω h1 h2
    exact ⟨h1, h2⟩
  have hN := ae_iff.1 hae
  -- ### union bound
  refine le_trans (measure_mono (μ := μ) (t :=
    {ω | Real.log (1 / (δ / 32)) / p.eta <
      ∑ κ ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ s, ∑ a, attT L P ℓ p πs k s a κ ω} ∪
    {ω | ∑ k ∈ Finset.Icc 1 K, X' k ω < ∑ k ∈ Finset.Icc 1 K, μ[X' k | ℱ (k - 1)] ω -
        p.eta / 2 * ∑ k ∈ Finset.Icc 1 K, μ[(fun ω' => X' k ω' ^ 2) | ℱ (k - 1)] ω -
        Real.log (1 / (δ / 32)) / p.eta} ∪
    {ω | (Real.exp 1 - 1) * ∑ k ∈ Finset.Icc 1 K, m' k ω + R * Real.log (1 / (δ / 32)) <
      ∑ k ∈ Finset.Icc 1 K, Y' k ω} ∪
    {ω | ¬ ∀ n, μ[X' (n + 1) | ℱ n] ω = mX L P ℓ p πs n m ω ∧
      μ[(fun ω' => X' (n + 1) ω' ^ 2) | ℱ n] ω = mX2 L P ℓ p πs n m ω}) ?_) ?_
  · intro ω hω
    obtain ⟨⟨hG, hA7⟩, hbad⟩ := hω
    simp only [Set.mem_setOf_eq] at hbad
    by_contra hn
    simp only [Set.mem_union, not_or, Set.mem_setOf_eq, not_lt, not_not] at hn
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hn
    have s1 : ∑ k ∈ Finset.Icc 1 K, μ[X' k | ℱ (k - 1)] ω =
        ∑ k ∈ Finset.range K, mX L P ℓ p πs k m ω := by
      rw [sum_Icc_shift (fun k => μ[X' k | ℱ (k - 1)] ω)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [Nat.add_sub_cancel]
      exact (n4 k).1
    have s2 : ∑ k ∈ Finset.Icc 1 K, μ[(fun ω' => X' k ω' ^ 2) | ℱ (k - 1)] ω =
        ∑ k ∈ Finset.range K, mX2 L P ℓ p πs k m ω := by
      rw [sum_Icc_shift (fun k => μ[(fun ω' => X' k ω' ^ 2) | ℱ (k - 1)] ω)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [Nat.add_sub_cancel]
      exact (n4 k).2
    have s3 : ∑ k ∈ Finset.Icc 1 K, X' k ω =
        ∑ k ∈ Finset.range K, Fx L P ℓ p πs k m ω (tr L P ℓ p k m ω) := by
      rw [sum_Icc_shift (fun k => X' k ω)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hX's k]
    have s4 : ∑ k ∈ Finset.Icc 1 K, m' k ω = ∑ k ∈ Finset.range K, mY L P ℓ p πs k m ω := by
      rw [sum_Icc_shift (fun k => m' k ω)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hm's k]
    have s5 : ∑ k ∈ Finset.Icc 1 K, Y' k ω =
        ∑ k ∈ Finset.range K, Fy L P ℓ p πs k m ω (tr L P ℓ p k m ω) := by
      rw [sum_Icc_shift (fun k => Y' k ω)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hY's k]
    rw [s1, s2, s3] at n2
    rw [s4, s5] at n3
    have he1 : Real.exp 1 - 1 ≤ 2 := by have := Real.exp_one_lt_d9; linarith
    have he0 : 0 ≤ Real.exp 1 - 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have hcoef : 5 / 2 * p.eta * (H : ℝ) ^ 3 + (Real.exp 1 - 1) * (cY H p * (H : ℝ) ^ 2) ≤
        1 / 2 * p.c1 * p.eta * (H : ℝ) ^ 3 := by
      rw [PF.c1_eq]
      have : (Real.exp 1 - 1) * (cY H p * (H : ℝ) ^ 2) ≤ 2 * (cY H p * (H : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right he1 (by positivity)
      linarith
    have hcb := core_bound L P hP ℓ p πs hπs hMp hν0 hγ hγ1 hθ hγe hcY hη hℓ m hm ω hG hA7
      (Real.log (1 / (δ / 32)) / p.eta) (R * Real.log (1 / (δ / 32))) (Real.exp 1 - 1) he0
      hcoef n1 n2 n3
    rw [hlogeq] at hcb
    have hΛ : Real.log (32 / δ) / p.eta ≤ p.iota / p.eta :=
      div_le_div_of_nonneg_right hlog hη.le
    have hRt : R * Real.log (32 / δ) ≤ 1 / p.eta * p.iota :=
      mul_le_mul hP3 hlog hlog0 (by positivity)
    have hiη : 0 ≤ p.iota / p.eta := by positivity
    have h3 : 3 / p.eta ≤ 3 * (p.iota / p.eta) := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hη.le
    have h4 : 1 / p.eta * p.iota = p.iota / p.eta := by ring
    have h5 : (20 : ℝ) * p.iota / p.eta = 20 * (p.iota / p.eta) := by ring
    linarith
  · refine le_trans (measure_union_le _ _) ?_
    refine le_trans (add_le_add (measure_union_le _ _) le_rfl) ?_
    refine le_trans (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl) ?_
    rw [hN, add_zero]
    have h3 : ENNReal.ofReal (3 * δ / 32) =
        ENNReal.ofReal (δ / 32) + ENNReal.ofReal (δ / 32) + ENNReal.ofReal (δ / 32) := by
      rw [← ENNReal.ofReal_add hδ'.le hδ'.le, ← ENNReal.ofReal_add (by positivity) hδ'.le]
      congr 1; ring
    rw [h3]
    exact add_le_add (add_le_add hatt hD2) hD1

end IntroDelayAMDP.A9P

open MeasureTheory IntroDelayAMDP in
theorem solution :
    ∃ C₀ : ℝ, ∀ C ≥ C₀, ∃ c > (0 : ℝ),
      ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      ∀ πstar : St → A → ℝ, IsPolicy πstar →
      let p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ
      tapeMeasure St A K H (goodEvent K L P ℓ p (K - 1) ∩ eventA7 K L P ℓ p ∩
        {ω | ∑ k ∈ Finset.range K, ∑ s, occS L P πstar s *
            (bonus2 p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s +
              1 / 2 * bonus1 p.c1 p.eta p.theta H (alg1Policy L P ℓ p ω k) (alg1QLow L P ℓ p ω k) s)
            + c * p.iota / p.eta < bias1 L P ℓ p ω πstar}) ≤ ENNReal.ofReal (3 * δ / 32) := IntroDelayAMDP.A9P.main_A9
