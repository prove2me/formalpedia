-- Prove2me | solution 1 for IntroDelayAMDP.Aux.A9.attempt_conc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:38:27.946883+00:00
-- url     : https://prove2.me/submissions/809205e8-b702-487d-a36b-467199897d7d

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_4a.hex_7e.Def_IntroDelayAMDP_tabParams
import Definitions.hex_ca.hex_a0.Def_IntroDelayAMDP_tapeMeasure
import Definitions.hex_c3.hex_c8.Def_IntroDelayAMDP_tapeFilt
import Definitions.hex_b6.hex_cb.Def_IntroDelayAMDP_runState
import Definitions.hex_a7.hex_7f.Def_IntroDelayAMDP_alg1Policy
import Definitions.hex_ae.hex_8f.Def_IntroDelayAMDP_alg1Traj
import Definitions.hex_c0.hex_03.Def_IntroDelayAMDP_alg1Ind
import Definitions.hex_c1.hex_63.Def_IntroDelayAMDP_accProb
import Definitions.hex_f0.hex_85.Def_IntroDelayAMDP_occ
import Theorems.hex_13.hex_fc.Thm_IntroDelayAMDP_lemma_A_8
import Theorems.hex_4f.hex_0c.Thm_IntroDelayAMDP_lemma_A_6
import Theorems.hex_0b.hex_24.Thm_IntroDelayAMDP_Infra_tape_measurability
import Theorems.hex_01.hex_a5.Thm_IntroDelayAMDP_Infra_run_invariants

namespace IntroDelayAMDP.Aux.AC

open MeasureTheory Set
open scoped unitInterval
open Classical

lemma meas_factor {Ω : Type*} (m : MeasurableSpace Ω) {D : Type} [Countable D] (d : Ω → D)
    (hd : ∀ x, MeasurableSet[m] {ω | d ω = x}) (Pr : D → Ω → Prop)
    (hPr : ∀ x, MeasurableSet[m] {ω | Pr x ω}) : MeasurableSet[m] {ω | Pr (d ω) ω} := by
  have : {ω | Pr (d ω) ω} = ⋃ x, ({ω | d ω = x} ∩ {ω | Pr x ω}) := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨d ω, rfl, h⟩, fun ⟨x, hx, h⟩ => hx ▸ h⟩
  rw [this]; exact MeasurableSet.iUnion (fun x => (hd x).inter (hPr x))

lemma comap_measf {Ω T : Type*} (t : Ω → T) (F : T → ℝ) :
    Measurable[MeasurableSpace.comap t ⊤] (fun ω => F (t ω)) := by
  intro B _
  exact ⟨F ⁻¹' B, MeasurableSpace.measurableSet_top, rfl⟩

lemma occIter_nonneg {St A : Type} [Fintype St] [DecidableEq St] [Fintype A]
    (P : St → A → St → ℝ) (hP : ∀ s a s', 0 ≤ P s a s') (π : St → A → ℝ)
    (hπ : ∀ s a, 0 ≤ π s a) (s0 : St) : ∀ n s, 0 ≤ occIter P π s0 n s := by
  intro n
  induction n with
  | zero => intro s; simp only [occIter]; split_ifs <;> norm_num
  | succ n ih =>
    intro s; simp only [occIter]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (ih x) (hπ x a)) (hP x a s)

lemma expPolicy_pos' {St A : Type} [Fintype A] [Nonempty A] (η : ℝ) (G : St → A → ℝ)
    (s : St) (a : A) : 0 < expPolicy η G s a :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

lemma exp_quarter_lt_two : Real.exp (1 / 4) < 2 := by
  have h := Real.exp_one_lt_d9
  have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  by_contra hc
  push Not at hc
  have : (2 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
  rw [h4] at this
  norm_num at this h
  linarith

lemma sum_fin_prod {St A : Type} [Fintype St] [Fintype A] (K : ℕ) (g : ℕ → St → A → ℝ) :
    ∑ i : Fin K × St × A, g i.1 i.2.1 i.2.2 = ∑ k ∈ Finset.range K, ∑ s, ∑ a, g k s a := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  exact Fin.sum_univ_eq_sum_range (fun k => ∑ s, ∑ a, g k s a) K

lemma params (C : ℝ) (hC : 100 ≤ C) (S A H K : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H)
    (hK : 1 ≤ K) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ (tabParams C 0 S A H K δ).nu ∧ 1 ≤ (tabParams C 0 S A H K δ).M ∧
      0 < (tabParams C 0 S A H K δ).gamma ∧ (tabParams C 0 S A H K δ).gamma ≤ 1 := by
  set p := tabParams C 0 S A H K δ with hpdef
  have hiota : p.iota = 2 * Real.log (C * S * A * H * K / δ) := rfl
  have hnu : p.nu = 10 * p.iota ^ 2 := rfl
  have heta : p.eta = min (1 / (C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + ((0 : ℕ) : ℝ))))
      (Real.sqrt ((H * Real.log A + p.iota ^ 3) / ((H : ℝ) ^ 3 * (p.nu + H) * p.iota * S * A * K))) :=
    rfl
  have hgamma : p.gamma = p.eta * (H : ℝ) ^ 2 := rfl
  have htheta : p.theta = C ^ 2 * p.eta * (H : ℝ) ^ 2 * (p.nu + H) * p.iota := rfl
  have hMdef : p.M = Nat.ceil (4 * p.iota / p.theta) := rfl
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hprod : C ≤ C * S * A * H * K := by
    have h1 : C ≤ C * S := le_mul_of_one_le_right (by linarith) hS'
    have h2 : C * S ≤ C * S * A := le_mul_of_one_le_right (by nlinarith) hA'
    have h3 : C * S * A ≤ C * S * A * H := le_mul_of_one_le_right (by nlinarith) hH'
    have h4 : C * S * A * H ≤ C * S * A * H * K := le_mul_of_one_le_right (by nlinarith) hK'
    linarith
  have hx : (100 : ℝ) ≤ C * S * A * H * K / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith
  have hlog : 1 ≤ Real.log (C * S * A * H * K / δ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hι : 1 ≤ p.iota := by rw [hiota]; linarith
  have hν : 0 ≤ p.nu := by rw [hnu]; positivity
  have hC0 : 0 < C := by linarith
  have hx1 : 0 < 1 / (C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + ((0 : ℕ) : ℝ))) := by
    have : 0 < p.iota := by linarith
    have : 0 < (H : ℝ) := by linarith
    positivity
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA'
  have hx2 : 0 < Real.sqrt ((H * Real.log A + p.iota ^ 3) /
      ((H : ℝ) ^ 3 * (p.nu + H) * p.iota * S * A * K)) := by
    apply Real.sqrt_pos.2
    have : 0 < p.iota := by linarith
    have : 0 < (H : ℝ) := by linarith
    have : 0 < (S : ℝ) := by linarith
    have : 0 < (A : ℝ) := by linarith
    have : 0 < (K : ℝ) := by linarith
    positivity
  have hη : 0 < p.eta := by rw [heta]; exact lt_min hx1 hx2
  have hηle : p.eta ≤ 1 / (C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + ((0 : ℕ) : ℝ))) := by
    rw [heta]; exact min_le_left _ _
  refine ⟨hν, ?_, ?_, ?_⟩
  · rw [hMdef]
    apply Nat.one_le_iff_ne_zero.2
    apply Nat.pos_iff_ne_zero.1
    apply Nat.ceil_pos.2
    have : 0 < p.theta := by
      rw [htheta]
      have : 0 < p.iota := by linarith
      have : 0 < (H : ℝ) := by linarith
      positivity
    have : 0 < p.iota := by linarith
    positivity
  · rw [hgamma]; have : 0 < (H : ℝ) := by linarith
    positivity
  · rw [hgamma]
    have hden : 1 ≤ C ^ 3 * (p.nu + H) * p.iota := by
      have : 1 ≤ C ^ 3 := one_le_pow₀ (by linarith)
      have : 1 ≤ p.nu + H := by linarith
      have h1 : 1 ≤ C ^ 3 * (p.nu + H) := by nlinarith
      nlinarith
    calc p.eta * (H : ℝ) ^ 2
        ≤ 1 / (C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + ((0 : ℕ) : ℝ))) * (H : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hηle (by positivity)
      _ = 1 / (C ^ 3 * (p.nu + H) * p.iota) := by
          have : (0:ℝ) < H := by linarith
          push_cast; rw [add_zero]; field_simp
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hden

section Run
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
  (ℓ : ℕ → St → A → ℝ) (p : AlgParams)

lemma runState_succ (ω : Tape St A K H) (κ : ℕ) :
    runState L P ℓ p ω (κ + 1) =
      algStep L P ℓ p (Classical.arbitrary A) (runState L P ℓ p ω κ) κ (coins ω κ) := rfl

lemma traj_self (ω : Tape St A K H) (κ : ℕ) :
    (runState L P ℓ p ω (κ + 1)).traj κ = alg1Traj L P ℓ p ω κ := by
  rw [runState_succ]
  show (if κ = κ then _ else _) = _
  rw [if_pos rfl]; rfl

lemma ind_frozen (ω : Tape St A K H) (k κ : ℕ) (s : St) (a : A) : ∀ n,
    ((runState L P ℓ p ω (κ + 1 + n)).ind k κ s a ↔ (runState L P ℓ p ω (κ + 1)).ind k κ s a) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show κ + 1 + (n + 1) = (κ + 1 + n) + 1 by omega, runState_succ]
    show (if κ = κ + 1 + n then _ else _) ↔ _
    rw [if_neg (by omega)]; exact ih

lemma pol_pos (ω : Tape St A K H) (k : ℕ) (s : St) (a : A) : 0 < alg1Policy L P ℓ p ω k s a := by
  unfold alg1Policy; exact expPolicy_pos' _ _ _ _

include hP in
lemma state_meas (m : MeasurableSpace (Tape St A K H)) (κ : ℕ) (hm : tapeFilt St A K H κ ≤ m)
    (Pr : AlgState St A → Tape St A K H → Prop) (hPr : ∀ x, MeasurableSet[m] {ω | Pr x ω}) :
    MeasurableSet[m] {ω | Pr (runState L P ℓ p ω κ) ω} := by
  obtain ⟨D, hD, d, Φ, hfib, heq⟩ := (Infra.tape_measurability (K := K) L P hP ℓ p).2.2.1 κ
  have : {ω | Pr (runState L P ℓ p ω κ) ω} = {ω | Pr (Φ (d ω)) ω} := by
    ext ω; simp [heq ω]
  rw [this]
  exact meas_factor m d (fun x => hm _ (hfib x)) (fun x ω => Pr (Φ x) ω) (fun x => hPr (Φ x))

include hP in
lemma state_measf (m : MeasurableSpace (Tape St A K H)) (κ : ℕ) (hm : tapeFilt St A K H κ ≤ m)
    (G : AlgState St A → Tape St A K H → ℝ) (hG : ∀ x, Measurable[m] (G x)) :
    Measurable[m] (fun ω => G (runState L P ℓ p ω κ) ω) := by
  intro T hT
  exact state_meas L P hP ℓ p m κ hm (fun x ω => G x ω ∈ T) (fun x => hG x hT)

include hP ℓ p in
lemma filt_mono {κ κ' : ℕ} (h : κ ≤ κ') : tapeFilt St A K H κ ≤ tapeFilt St A K H κ' :=
  (Infra.tape_measurability (K := K) L P hP ℓ p).2.1 κ κ' h

include hP in
lemma act_meas (κ k : ℕ) (s : St) (a : A) :
    MeasurableSet[tapeFilt St A K H κ] {ω | (runState L P ℓ p ω κ).active k s a} :=
  state_meas L P hP ℓ p _ κ le_rfl (fun x _ => x.active k s a) (fun _ => MeasurableSet.const _)

include hP in
lemma ind_meas (κ k : ℕ) (s : St) (a : A) :
    MeasurableSet[tapeFilt St A K H (κ + 1)] {ω | alg1Ind L P ℓ p ω k κ s a} := by
  by_cases hκ : κ < K
  · have : {ω : Tape St A K H | alg1Ind L P ℓ p ω k κ s a} =
        {ω : Tape St A K H | (runState L P ℓ p ω (κ + 1)).ind k κ s a} := by
      ext ω
      have hfr := ind_frozen L P ℓ p ω k κ s a (K - κ - 1)
      rw [show κ + 1 + (K - κ - 1) = K by omega] at hfr
      simp only [mem_ofPred_eq]; unfold alg1Ind; exact hfr
    rw [this]
    exact state_meas L P hP ℓ p _ (κ + 1) le_rfl (fun x _ => x.ind k κ s a)
      (fun _ => MeasurableSet.const _)
  · show MeasurableSet[tapeFilt St A K H (κ + 1)] {ω | (runState L P ℓ p ω K).ind k κ s a}
    exact state_meas L P hP ℓ p _ K (filt_mono L P hP ℓ p (by omega)) (fun x _ => x.ind k κ s a)
      (fun _ => MeasurableSet.const _)

include hP in
lemma pol_measf (m : MeasurableSpace (Tape St A K H)) (j : ℕ) (hm : tapeFilt St A K H j ≤ m)
    (G : (St → A → ℝ) → Tape St A K H → ℝ) (hG : ∀ π, Measurable[m] (G π)) :
    Measurable[m] (fun ω => G (alg1Policy L P ℓ p ω j) ω) :=
  state_measf L P hP ℓ p m j hm (fun x ω => G (expPolicy p.eta x.cumG) ω) (fun _ => hG _)

include hP in
lemma traj_comap_le_filt (κ : ℕ) :
    MeasurableSpace.comap (fun ω => alg1Traj L P ℓ p ω κ) (⊤ : MeasurableSpace (ℕ → St × A)) ≤
      tapeFilt St A K H (κ + 1) := by
  rintro s ⟨T, -, rfl⟩
  have : (fun ω : Tape St A K H => alg1Traj L P ℓ p ω κ) ⁻¹' T =
      {ω | (runState L P ℓ p ω (κ + 1)).traj κ ∈ T} := by
    ext ω; simp [traj_self]
  rw [this]
  exact state_meas L P hP ℓ p _ (κ + 1) le_rfl (fun x _ => x.traj κ ∈ T) (fun _ => MeasurableSet.const _)

include hP in
lemma αb_meas (k κ : ℕ) (hk : k ≤ κ) (s : St) (a : A) :
    Measurable[tapeFilt St A K H κ ⊔
        MeasurableSpace.comap (fun ω => alg1Traj L P ℓ p ω κ) (⊤ : MeasurableSpace (ℕ → St × A))]
      (fun ω => (if alg1Traj L P ℓ p ω κ (L.layer s) = (s, a) then (1:ℝ) else 0) *
        accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ)
          (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω κ i)) := by
  refine pol_measf L P hP ℓ p _ k ((filt_mono L P hP ℓ p hk).trans le_sup_left)
    (fun π ω => (if alg1Traj L P ℓ p ω κ (L.layer s) = (s, a) then (1:ℝ) else 0) *
      accProb π (alg1Policy L P ℓ p ω κ) (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω κ i))
    (fun π => ?_)
  refine pol_measf L P hP ℓ p _ κ le_sup_left
    (fun π' ω => (if alg1Traj L P ℓ p ω κ (L.layer s) = (s, a) then (1:ℝ) else 0) *
      accProb π π' (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω κ i)) (fun π' => ?_)
  exact (comap_measf (fun ω => alg1Traj L P ℓ p ω κ)
    (fun t => (if t (L.layer s) = (s, a) then (1:ℝ) else 0) *
      accProb π π' (fun i : Fin (L.layer s + 1) => t i))).mono le_sup_right le_rfl

end Run

end IntroDelayAMDP.Aux.AC

open MeasureTheory Set
open IntroDelayAMDP IntroDelayAMDP.Aux.AC

open Classical in
theorem solution :
    ∃ C₀ : ℝ, ∀ C ≥ C₀,
      ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      let p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ
      let pr : ℕ → St → A → Tape St A K H → ℝ := fun k s a ω =>
        p.gamma + (1 - p.gamma) * occ L P (alg1Policy L P ℓ p ω k) s a / 2
      ∀ (E : ℕ → St → A → Set (Tape St A K H)),
      (∀ k s a, MeasurableSet[tapeFilt St A K H (k + 1)] (E k s a)) →
      ∀ (ε : ℕ → St → A → Tape St A K H → ℝ),
      (∀ k s a, Measurable[tapeFilt St A K H (k + 1)] (ε k s a)) →
      (∀ k s a ω, 0 ≤ ε k s a ω ∧ ε k s a ω ≤ 1 / 2) →
      ∀ (c : ℕ → St → A → ℕ → Tape St A K H → ℝ),
      (∀ k s a κ, k < κ → Measurable[tapeFilt St A K H κ] (c k s a κ)) →
      (∀ k s a κ ω, 0 ≤ c k s a κ ω) →
      ∀ lam δ' : ℝ, 0 < lam → 0 < δ' → δ' < 1 →
      let att : ℕ → St → A → ℕ → Set (Tape St A K H) := fun k s a κ =>
        {ω | ω ∈ E k s a ∧ (runState L P ℓ p ω κ).active k s a}
      let I : ℕ → St → A → ℕ → Tape St A K H → ℝ := fun k s a κ ω =>
        if alg1Ind L P ℓ p ω k κ s a then 1 else 0
      ((∀ k s a κ ω, κ < K → ω ∈ att k s a κ →
          (1 + (p.nu + 1) * H) * lam * c k s a κ ω ≤ ε k s a ω * pr k s a ω) →
        tapeMeasure St A K H {ω | Real.log (1 / δ') / lam <
          ∑ κ ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ s, ∑ a,
            if ω ∈ att k s a κ then
              c k s a κ ω * (1 - I k s a κ ω / ((1 - ε k s a ω) * pr k s a ω)) else 0}
          ≤ ENNReal.ofReal δ') ∧
      ((∀ k s a κ ω, κ < K → ω ∈ att k s a κ →
          (1 + 4 * (p.nu + 1) * H) * lam * c k s a κ ω ≤ ε k s a ω * pr k s a ω) →
        tapeMeasure St A K H {ω | Real.log (1 / δ') / lam <
          ∑ κ ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ s, ∑ a,
            if ω ∈ att k s a κ then
              c k s a κ ω * (I k s a κ ω / ((1 + ε k s a ω) * pr k s a ω) - 1) else 0}
          ≤ ENNReal.ofReal δ') := by
  obtain ⟨C6, hC6⟩ := IntroDelayAMDP.lemma_A_6
  refine ⟨max 100 C6, fun C hC St A _ _ _ _ H K L P hP ℓ hℓ δ hδ0 hδ1 hK => ?_⟩
  intro p pr E hE ε hεm hε c hcm hc0 lam δ' hlam hδ'0 hδ'1 att I
  have hprob : IsProbabilityMeasure (tapeMeasure St A K H) := by
    unfold tapeMeasure; infer_instance
  have h6 := hC6 C (le_of_max_le_right hC) St A H K L P hP ℓ hℓ δ hδ0 hδ1 hK
  dsimp only at h6
  have hH : 1 ≤ H := by have := L.layer_lt L.s0; omega
  have hS : 1 ≤ Fintype.card St := Fintype.card_pos_iff.2 ⟨L.s0⟩
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  obtain ⟨hν, hM, hγ0, hγ1⟩ := params C (le_of_max_le_left hC) _ _ H K hS hA hH hK δ hδ0 hδ1
  have hν' : 0 ≤ p.nu := hν
  have hM' : 1 ≤ p.M := hM
  have hγ0' : 0 < p.gamma := hγ0
  have hγ1' : p.gamma ≤ 1 := hγ1
  clear hν hM hγ0 hγ1
  have tm := Infra.tape_measurability (K := K) L P hP ℓ p
  have ri := fun ω : Tape St A K H => Infra.run_invariants L P ℓ p hM' hν' ω
  have hact : ∀ ω κ k s a, (runState L P ℓ p ω κ).active k s a → k < κ :=
    fun ω κ k s a h => ((ri ω).1 κ k s a h).1
  set μ := tapeMeasure St A K H with hμ
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Tape St A K H)) :=
    { seq := fun κ => tapeFilt St A K H κ, mono' := fun i j hij => tm.2.1 i j hij, le' := tm.1 }
  let 𝒯 : ℕ → MeasurableSpace (Tape St A K H) := fun κ =>
    MeasurableSpace.comap (fun ω => alg1Traj L P ℓ p ω κ) (⊤ : MeasurableSpace (ℕ → St × A))
  have h𝒯 : ∀ κ, 𝒯 κ ≤ ℱ (κ + 1) := fun κ => traj_comap_le_filt L P hP ℓ p κ
  have hmF : ∀ κ, ℱ κ ⊔ 𝒯 κ ≤ (inferInstance : MeasurableSpace (Tape St A K H)) :=
    fun κ => sup_le (tm.1 κ) ((h𝒯 κ).trans (tm.1 (κ + 1)))
  let act : ℕ → St → A → ℕ → Set (Tape St A K H) := fun k s a κ =>
    {ω | (runState L P ℓ p ω κ).active k s a}
  let att' : Fin K × St × A → ℕ → Set (Tape St A K H) := fun i κ =>
    if (i.1 : ℕ) < κ ∧ κ < K then E i.1 i.2.1 i.2.2 ∩ act i.1 i.2.1 i.2.2 κ else ∅
  let αb6 : ℕ → St → A → ℕ → Tape St A K H → ℝ := fun k s a κ ω =>
    (if alg1Traj L P ℓ p ω κ (L.layer s) = (s, a) then 1 else 0) *
      accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ)
        (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω κ i)
  let αb' : Fin K × St × A → ℕ → Tape St A K H → ℝ := fun i κ =>
    if (i.1 : ℕ) < κ then (att' i κ).indicator (αb6 i.1 i.2.1 i.2.2 κ) else 0
  let c' : Fin K × St × A → ℕ → Tape St A K H → ℝ := fun i κ =>
    if (i.1 : ℕ) < κ then c i.1 i.2.1 i.2.2 κ else 0
  let I' : Fin K × St × A → ℕ → Tape St A K H → ℝ := fun i κ => I i.1 i.2.1 i.2.2 κ
  let pr' : Fin K × St × A → Tape St A K H → ℝ := fun i => pr i.1 i.2.1 i.2.2
  let ε' : Fin K × St × A → Tape St A K H → ℝ := fun i => ε i.1 i.2.1 i.2.2
  have hmem : ∀ i κ ω, ω ∈ att' i κ ↔ (((i.1 : ℕ) < κ ∧ κ < K) ∧ ω ∈ E i.1 i.2.1 i.2.2 ∧
      (runState L P ℓ p ω κ).active i.1 i.2.1 i.2.2) := by
    intro i κ ω
    simp only [att']
    split_ifs with h
    · simp only [mem_inter_iff, act, mem_ofPred_eq, h, true_and]
    · simp only [mem_empty_iff_false, false_iff]
      rintro ⟨h', -⟩; exact h h'
  have hmemK : ∀ i κ ω, κ < K → (ω ∈ att' i κ ↔ ω ∈ att i.1 i.2.1 i.2.2 κ) := by
    intro i κ ω hκ
    rw [hmem]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hact ω κ _ _ _ h2, hκ⟩, h1, h2⟩
  -- measurability of the attempt events
  have hatt : ∀ i κ, MeasurableSet[ℱ κ] (att' i κ) := by
    intro i κ
    show MeasurableSet[tapeFilt St A K H κ] (att' i κ)
    simp only [att']
    split_ifs with h
    · exact (tm.2.1 _ _ h.1 _ (hE _ _ _)).inter (act_meas L P hP ℓ p κ _ _ _)
    · exact @MeasurableSet.empty _ (tapeFilt St A K H κ)
  have hI01 : ∀ i κ ω, I' i κ ω = 0 ∨ I' i κ ω = 1 := by
    intro i κ ω; simp only [I', I]; split_ifs <;> simp
  have hImeas : ∀ (k : ℕ) s a κ, Measurable[tapeFilt St A K H (κ + 1)] (I k s a κ) := by
    intro k s a κ
    show Measurable[tapeFilt St A K H (κ + 1)]
      (fun ω => if alg1Ind L P ℓ p ω k κ s a then (1 : ℝ) else 0)
    exact Measurable.ite (ind_meas L P hP ℓ p κ k s a) measurable_const measurable_const
  have hαm : ∀ i κ, Measurable[ℱ κ ⊔ 𝒯 κ] (αb' i κ) := by
    intro i κ
    simp only [αb']
    split_ifs with h
    · exact Measurable.indicator (αb_meas L P hP ℓ p _ κ h.le _ _)
        ((le_sup_left : ℱ κ ≤ ℱ κ ⊔ 𝒯 κ) _ (hatt i κ))
    · exact measurable_const
  have hαb6 : ∀ k s a κ ω, κ < K → (runState L P ℓ p ω κ).active k s a →
      0 ≤ αb6 k s a κ ω ∧ αb6 k s a κ ω ≤ 1 := by
    intro k s a κ ω hκ hω
    have hacc0 : 0 ≤ accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ)
        (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω κ i) := by
      unfold accProb
      apply mul_nonneg (by norm_num)
      apply Finset.prod_nonneg
      intro i _
      exact div_nonneg (pol_pos L P ℓ p ω _ _ _).le (pol_pos L P ℓ p ω _ _ _).le
    have hacc1 := (h6 κ hκ).1 k s a ω hω
    have he := exp_quarter_lt_two
    simp only [αb6]
    split_ifs
    · constructor <;> nlinarith
    · constructor <;> norm_num
  have hα01 : ∀ i κ ω, 0 ≤ αb' i κ ω ∧ αb' i κ ω ≤ 1 := by
    intro i κ ω
    simp only [αb']
    split_ifs with h
    · by_cases hω : ω ∈ att' i κ
      · rw [indicator_of_mem hω]
        obtain ⟨⟨-, hκ⟩, -, hω2⟩ := (hmem i κ ω).1 hω
        exact hαb6 _ _ _ κ ω hκ hω2
      · rw [indicator_of_notMem hω]; norm_num
    · simp
  -- at most `(ν+1)H` attempts with a positive acceptance probability
  have hαpos : ∀ κ ω, ((Finset.univ.filter (fun i => ω ∈ att' i κ ∧ 0 < αb' i κ ω)).card : ℝ) ≤
      (p.nu + 1) * H := by
    intro κ ω
    let V : Finset (St × A) :=
      Finset.univ.filter (fun x => alg1Traj L P ℓ p ω κ (L.layer x.1) = x)
    have hV : V.card ≤ H := by
      calc V.card ≤ (Finset.range H).card := by
            refine Finset.card_le_card_of_injOn (fun x => L.layer x.1) ?_ ?_
            · intro x _
              simp only [Finset.coe_range, mem_Iio]
              exact L.layer_lt x.1
            · intro x hx y hy hxy
              simp only [V, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hx hy
              simp only at hxy
              rw [← hx, ← hy, hxy]
        _ = H := Finset.card_range H
    let Fk : St × A → Finset (Fin K) := fun x =>
      Finset.univ.filter (fun k : Fin K => (runState L P ℓ p ω κ).active k x.1 x.2)
    have hsub : Finset.univ.filter (fun i => ω ∈ att' i κ ∧ 0 < αb' i κ ω) ⊆
        V.biUnion (fun x => (Fk x).image (fun k => (k, x.1, x.2))) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨hω, hpos⟩ := hi
      obtain ⟨⟨hik, -⟩, -, hact'⟩ := (hmem i κ ω).1 hω
      have htraj : alg1Traj L P ℓ p ω κ (L.layer i.2.1) = (i.2.1, i.2.2) := by
        by_contra hne
        simp only [αb', if_pos hik, indicator_of_mem hω, αb6, if_neg hne, zero_mul,
          lt_irrefl] at hpos
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, V, Fk]
      exact ⟨(i.2.1, i.2.2), htraj, i.1, hact', rfl⟩
    have hcardk : ∀ x : St × A, ((Fk x).card : ℝ) ≤ p.nu + 1 := by
      intro x
      have h1 : (Fk x).card ≤ ((Finset.range κ).filter
          (fun k => (runState L P ℓ p ω κ).active k x.1 x.2)).card := by
        refine Finset.card_le_card_of_injOn (fun k => (k : ℕ)) ?_ ?_
        · intro k hk
          simp only [Fk, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hk
          simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq]
          exact ⟨hact ω κ _ _ _ hk, hk⟩
        · intro a _ b _ h; exact Fin.ext h
      have h2 := (ri ω).2.1 κ x.1 x.2
      have h3 : ((Fk x).card : ℝ) ≤ (((Finset.range κ).filter
          (fun k => (runState L P ℓ p ω κ).active k x.1 x.2)).card : ℝ) := by exact_mod_cast h1
      linarith
    calc ((Finset.univ.filter (fun i => ω ∈ att' i κ ∧ 0 < αb' i κ ω)).card : ℝ)
        ≤ ((V.biUnion (fun x => (Fk x).image (fun k => (k, x.1, x.2)))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ x ∈ V, (((Fk x).image (fun k => (k, x.1, x.2))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ x ∈ V, (p.nu + 1) := Finset.sum_le_sum fun x _ =>
          (Nat.cast_le.2 Finset.card_image_le).trans (hcardk x)
      _ = V.card * (p.nu + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ H * (p.nu + 1) := by
          have : (V.card : ℝ) ≤ H := by exact_mod_cast hV
          nlinarith
      _ = (p.nu + 1) * H := mul_comm _ _
  -- positivity of the means
  have hocc : ∀ (k : ℕ) s a (ω : Tape St A K H), 0 ≤ occ L P (alg1Policy L P ℓ p ω k) s a := by
    intro k s a ω
    unfold occ occS
    exact mul_nonneg (occIter_nonneg P hP.1 _ (fun s a => (pol_pos L P ℓ p ω k s a).le) L.s0 _ _)
      (pol_pos L P ℓ p ω k s a).le
  have hp : ∀ i ω, 0 < pr' i ω := by
    intro i ω
    have := hocc i.1 i.2.1 i.2.2 ω
    show 0 < p.gamma + (1 - p.gamma) * occ L P (alg1Policy L P ℓ p ω i.1) i.2.1 i.2.2 / 2
    have : 0 ≤ (1 - p.gamma) * occ L P (alg1Policy L P ℓ p ω i.1) i.2.1 i.2.2 :=
      mul_nonneg (by linarith) this
    linarith
  have hε' : ∀ i ω, 0 ≤ ε' i ω ∧ ε' i ω ≤ 1 / 2 := fun i ω => hε _ _ _ ω
  have hpε : ∀ i κ, Measurable[ℱ κ] ((att' i κ).indicator (pr' i)) ∧
      Measurable[ℱ κ] ((att' i κ).indicator (ε' i)) := by
    intro i κ
    by_cases hg : (i.1 : ℕ) < κ ∧ κ < K
    · refine ⟨Measurable.indicator ?_ (hatt i κ), Measurable.indicator ?_ (hatt i κ)⟩
      · exact pol_measf L P hP ℓ p _ (i.1) (tm.2.1 _ _ hg.1.le)
          (fun π _ => p.gamma + (1 - p.gamma) * occ L P π i.2.1 i.2.2 / 2)
          (fun _ => measurable_const)
      · exact (hεm _ _ _).mono (tm.2.1 _ _ hg.1) le_rfl
    · simp only [att', if_neg hg, indicator_empty]
      exact ⟨measurable_const, measurable_const⟩
  have hc0' : ∀ i κ ω, 0 ≤ c' i κ ω := by
    intro i κ ω; simp only [c']; split_ifs
    · exact hc0 _ _ _ _ _
    · exact le_rfl
  have hcm' : ∀ i κ, Measurable[ℱ κ] (c' i κ) := by
    intro i κ; simp only [c']; split_ifs with h
    · exact hcm _ _ _ _ h
    · exact measurable_const
  -- integrability helpers
  have hintb : ∀ (g : Tape St A K H → ℝ), Measurable g → (∀ ω, |g ω| ≤ 1) → Integrable g μ :=
    fun g hg hb => Integrable.of_bound hg.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  have hαb6m : ∀ (k : ℕ) s a κ, k ≤ κ → Measurable (αb6 k s a κ) := fun k s a κ hk =>
    (αb_meas L P hP ℓ p k κ hk s a).mono (hmF κ) le_rfl
  -- the conditional means (`hmean`)
  have hmean : ∀ i κ, μ[(att' i κ).indicator (fun ω => p.gamma + (1 - p.gamma) * αb' i κ ω) | ℱ κ]
      =ᵐ[μ] (att' i κ).indicator (pr' i) := by
    intro i κ
    by_cases hg : (i.1 : ℕ) < κ ∧ κ < K
    · set Ei := E i.1 i.2.1 i.2.2 with hEi
      set Ai := act i.1 i.2.1 i.2.2 κ with hAi
      have hset : att' i κ = Ei ∩ Ai := by simp only [att', if_pos hg]; rfl
      have hEm : MeasurableSet[ℱ κ] Ei := tm.2.1 _ _ hg.1 _ (hE _ _ _)
      have hAm : MeasurableSet[ℱ κ] Ai := act_meas L P hP ℓ p κ _ _ _
      have hAm' : MeasurableSet Ai := tm.1 κ _ hAm
      set f6 := αb6 i.1 i.2.1 i.2.2 κ with hf6
      have hfun : (att' i κ).indicator (fun ω => p.gamma + (1 - p.gamma) * αb' i κ ω) =
          Ei.indicator ((fun ω => p.gamma * Ai.indicator (fun _ => (1 : ℝ)) ω) +
            (1 - p.gamma) • Ai.indicator f6) := by
        funext ω
        by_cases h1 : ω ∈ Ei <;> by_cases h2 : ω ∈ Ai
        · have hω : ω ∈ att' i κ := by rw [hset]; exact ⟨h1, h2⟩
          simp only [indicator_of_mem hω, indicator_of_mem h1, indicator_of_mem h2, αb', if_pos hg.1,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
          rfl
        · have hω : ω ∉ att' i κ := by rw [hset]; exact fun h => h2 h.2
          simp [indicator_of_notMem hω, indicator_of_mem h1, indicator_of_notMem h2]
        · have hω : ω ∉ att' i κ := by rw [hset]; exact fun h => h1 h.1
          simp [indicator_of_notMem hω, indicator_of_notMem h1]
        · have hω : ω ∉ att' i κ := by rw [hset]; exact fun h => h1 h.1
          simp [indicator_of_notMem hω, indicator_of_notMem h1]
      have hi1 : Integrable (fun ω => p.gamma * Ai.indicator (fun _ => (1 : ℝ)) ω) μ := by
        refine (hintb _ (Measurable.indicator measurable_const hAm') ?_).const_mul p.gamma
        intro ω; by_cases h : ω ∈ Ai <;> simp [h]
      have hi2' : Integrable (Ai.indicator f6) μ := by
        refine hintb _ (Measurable.indicator (hαb6m _ _ _ _ hg.1.le) hAm') ?_
        intro ω; by_cases h : ω ∈ Ai
        · rw [indicator_of_mem h]
          obtain ⟨h0, h1⟩ := hαb6 _ _ _ κ ω hg.2 h
          rw [abs_le]; constructor <;> linarith
        · simp [h]
      have hi2 : Integrable ((1 - p.gamma) • Ai.indicator f6) μ := hi2'.smul _
      have hc1 : μ[(fun ω => p.gamma * Ai.indicator (fun _ => (1 : ℝ)) ω) | ℱ κ] =
          (fun ω => p.gamma * Ai.indicator (fun _ => (1 : ℝ)) ω) :=
        condExp_of_stronglyMeasurable (tm.1 κ)
          ((Measurable.indicator measurable_const hAm).const_mul p.gamma).stronglyMeasurable hi1
      have hc2 : μ[(1 - p.gamma) • Ai.indicator f6 | ℱ κ] =ᵐ[μ]
          (1 - p.gamma) • Ai.indicator (fun ω => occ L P (alg1Policy L P ℓ p ω i.1) i.2.1 i.2.2 / 2) :=
        (condExp_smul (1 - p.gamma) (Ai.indicator f6) (ℱ κ)).trans
          (((h6 κ hg.2).2.1 i.1 i.2.1 i.2.2).const_smul (1 - p.gamma))
      have hsum := (condExp_add hi1 hi2 (ℱ κ)).trans ((Filter.EventuallyEq.of_eq hc1).add hc2)
      rw [hfun]
      refine (condExp_indicator (hi1.add hi2) hEm).trans ?_
      filter_upwards [hsum] with ω hae
      by_cases h1 : ω ∈ Ei <;> by_cases h2 : ω ∈ Ai
      · have hω : ω ∈ att' i κ := by rw [hset]; exact ⟨h1, h2⟩
        rw [indicator_of_mem h1, hae, indicator_of_mem hω]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, indicator_of_mem h2, pr', pr]
        ring
      · have hω : ω ∉ att' i κ := by rw [hset]; exact fun h => h2 h.2
        rw [indicator_of_mem h1, hae, indicator_of_notMem hω]
        simp [indicator_of_notMem h2]
      · have hω : ω ∉ att' i κ := by rw [hset]; exact fun h => h1 h.1
        rw [indicator_of_notMem h1, indicator_of_notMem hω]
      · have hω : ω ∉ att' i κ := by rw [hset]; exact fun h => h1 h.1
        rw [indicator_of_notMem h1, indicator_of_notMem hω]
    · simp only [att', if_neg hg, indicator_empty]
      rw [condExp_const (tm.1 κ)]
  -- conditional independence (`hind`)
  have hpt : ∀ (b : Fin K × St × A → Bool) (κ : ℕ) i ω,
      (if b i = true then I' i κ ω else 1 - I' i κ ω) =
        if (alg1Ind L P ℓ p ω i.1 κ i.2.1 i.2.2 ↔ b i = true) then (1 : ℝ) else 0 := by
    intro b κ i ω
    simp only [I', I]
    cases b i <;> by_cases h : alg1Ind L P ℓ p ω (↑i.1) κ i.2.1 i.2.2 <;> simp [h]
  have hind : ∀ κ (J : Finset (Fin K × St × A)) (b : Fin K × St × A → Bool),
      μ[(⋂ i ∈ J, att' i κ).indicator
          (fun ω => ∏ i ∈ J, if b i = true then I' i κ ω else 1 - I' i κ ω) | ℱ κ ⊔ 𝒯 κ] =ᵐ[μ]
        (⋂ i ∈ J, att' i κ).indicator (fun ω => ∏ i ∈ J,
          if b i = true then p.gamma + (1 - p.gamma) * αb' i κ ω
          else 1 - (p.gamma + (1 - p.gamma) * αb' i κ ω)) := by
    intro κ J b
    by_cases hgood : ∀ i ∈ J, (i.1 : ℕ) < κ ∧ κ < K
    · by_cases hJ : J = ∅
      · subst hJ
        simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, indicator_univ,
          Finset.prod_empty]
        rw [condExp_const (hmF κ)]
      obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.2 hJ
      have hκ : κ < K := (hgood i0 hi0).2
      let Fset : Set (Tape St A K H) := ⋂ i ∈ J, E i.1 i.2.1 i.2.2
      let G : Set (Tape St A K H) := ⋂ i ∈ J, act i.1 i.2.1 i.2.2 κ
      have hFset : MeasurableSet[ℱ κ] Fset :=
        Finset.measurableSet_biInter J (fun i hi => tm.2.1 _ _ (hgood i hi).1 _ (hE _ _ _))
      have hset : (⋂ i ∈ J, att' i κ) = Fset ∩ G := by
        ext ω
        simp only [mem_inter_iff, mem_iInter, Fset, G]
        constructor
        · intro h
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · exact (((hmem i κ ω).1 (h i hi)).2).1
          · exact (((hmem i κ ω).1 (h i hi)).2).2
        · rintro ⟨h1, h2⟩ i hi
          exact (hmem i κ ω).2 ⟨hgood i hi, h1 i hi, h2 i hi⟩
      let emb : Fin K × St × A → ℕ × St × A := fun i => ((i.1 : ℕ), i.2.1, i.2.2)
      have hemb : Function.Injective emb := by
        intro x y h
        simp only [emb, Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Prod.ext h.2.1 h.2.2)
      let b' : ℕ × St × A → Bool := fun j => if h : j.1 < K then b (⟨j.1, h⟩, j.2.1, j.2.2) else false
      have hb' : ∀ i, b' (emb i) = b i := by
        intro i
        show (if h : (i.1 : ℕ) < K then b (⟨i.1, h⟩, i.2.1, i.2.2) else false) = b i
        rw [dif_pos i.1.2]
      have hA6 := (h6 κ hκ).2.2 (J.image emb) b'
      let f1 : Tape St A K H → ℝ := fun ω => ∏ i ∈ J, if b i = true then I' i κ ω else 1 - I' i κ ω
      let h6f : Tape St A K H → ℝ := fun ω => ∏ i ∈ J,
          if b i = true then p.gamma + (1 - p.gamma) * αb6 i.1 i.2.1 i.2.2 κ ω
          else 1 - (p.gamma + (1 - p.gamma) * αb6 i.1 i.2.1 i.2.2 κ ω)
      have e1 : (⋂ j ∈ J.image emb, {ω : Tape St A K H | (runState L P ℓ p ω κ).active j.1 j.2.1 j.2.2}).indicator
            (fun ω => ∏ j ∈ J.image emb,
              if (alg1Ind L P ℓ p ω j.1 κ j.2.1 j.2.2 ↔ b' j = true) then (1 : ℝ) else 0)
          = G.indicator f1 := by
        rw [Finset.set_biInter_finset_image]
        congr 1
        funext ω
        rw [Finset.prod_image (hemb.injOn)]
        exact Finset.prod_congr rfl (fun i _ => by rw [hb' i]; exact (hpt b κ i ω).symm)
      have e2 : (⋂ j ∈ J.image emb, {ω : Tape St A K H | (runState L P ℓ p ω κ).active j.1 j.2.1 j.2.2}).indicator
            (fun ω => ∏ j ∈ J.image emb,
              if b' j = true then p.gamma + (1 - p.gamma) * αb6 j.1 j.2.1 j.2.2 κ ω
              else 1 - (p.gamma + (1 - p.gamma) * αb6 j.1 j.2.1 j.2.2 κ ω))
          = G.indicator h6f := by
        rw [Finset.set_biInter_finset_image]
        congr 1
        funext ω
        rw [Finset.prod_image (hemb.injOn)]
        exact Finset.prod_congr rfl (fun i _ => by rw [hb' i])
      have hA6' : μ[G.indicator f1 | ℱ κ ⊔ 𝒯 κ] =ᵐ[μ] G.indicator h6f := by
        rw [← e1, ← e2]; exact hA6
      have hGm : MeasurableSet G :=
        Finset.measurableSet_biInter J (fun i _ => tm.1 κ _ (act_meas L P hP ℓ p κ _ _ _))
      have hf1m : Measurable f1 := by
        refine Finset.measurable_prod J (fun i _ => ?_)
        have hIm : Measurable (I' i κ) := (hImeas _ _ _ κ).mono (tm.1 (κ + 1)) le_rfl
        by_cases hb : b i = true
        · simp only [hb, if_true]; exact hIm
        · simp only [hb]; exact measurable_const.sub hIm
      have hf1b : ∀ ω, |f1 ω| ≤ 1 := by
        intro ω
        have : ∀ i ∈ J, 0 ≤ (if b i = true then I' i κ ω else 1 - I' i κ ω) ∧
            (if b i = true then I' i κ ω else 1 - I' i κ ω) ≤ 1 := by
          intro i _
          rcases hI01 i κ ω with h | h <;> cases b i <;> simp [h]
        rw [abs_le]
        constructor
        · have := Finset.prod_nonneg (fun i hi => (this i hi).1); linarith
        · exact Finset.prod_le_one (fun i hi => (this i hi).1) (fun i hi => (this i hi).2)
      have hint : Integrable (G.indicator f1) μ := by
        refine hintb _ (hf1m.indicator hGm) (fun ω => ?_)
        by_cases h : ω ∈ G
        · rw [indicator_of_mem h]; exact hf1b ω
        · simp [h]
      calc μ[(⋂ i ∈ J, att' i κ).indicator f1 | ℱ κ ⊔ 𝒯 κ]
          = μ[Fset.indicator (G.indicator f1) | ℱ κ ⊔ 𝒯 κ] := by
            rw [hset, indicator_indicator]
        _ =ᵐ[μ] Fset.indicator (μ[G.indicator f1 | ℱ κ ⊔ 𝒯 κ]) :=
            condExp_indicator hint ((le_sup_left : ℱ κ ≤ ℱ κ ⊔ 𝒯 κ) _ hFset)
        _ =ᵐ[μ] Fset.indicator (G.indicator h6f) := by
            filter_upwards [hA6'] with ω hae
            by_cases h : ω ∈ Fset
            · rw [indicator_of_mem h, indicator_of_mem h, hae]
            · rw [indicator_of_notMem h, indicator_of_notMem h]
        _ = _ := by
            rw [indicator_indicator, ← hset]
            refine indicator_congr (fun ω hω => Finset.prod_congr rfl (fun i hi => ?_))
            have hωi : ω ∈ att' i κ := mem_iInter₂.1 hω i hi
            simp only [αb', if_pos (hgood i hi).1, indicator_of_mem hωi]
    · push Not at hgood
      obtain ⟨i0, hi0, hbad⟩ := hgood
      have hempty : (⋂ i ∈ J, att' i κ) = ∅ := by
        apply eq_empty_of_subset_empty
        intro ω hω
        have h0 := (hmem i0 κ ω).1 (mem_iInter₂.1 hω i0 hi0)
        exact absurd h0.1.2 (not_lt.2 (hbad h0.1.1))
      rw [hempty, indicator_empty, indicator_empty, condExp_const (hmF κ)]
  -- apply Lemma A.8
  have h8 := IntroDelayAMDP.lemma_A_8 μ ℱ 𝒯 h𝒯 K p.gamma (p.nu + 1) (H : ℝ) ⟨hγ0'.le, hγ1'⟩ att' hatt
    I' hI01 (fun i κ => hImeas _ _ _ κ) αb' hαm hα01 hαpos hind pr' hp hmean ε' hε' hpε c' hc0'
    hcm' lam δ' hlam hδ'0 hδ'1
  have hterm : ∀ (F : ℕ → St → A → ℕ → Tape St A K H → ℝ) ω κ, κ < K →
      ∑ i : Fin K × St × A, (att' i κ).indicator (fun ω => F i.1 i.2.1 i.2.2 κ ω) ω =
        ∑ k ∈ Finset.range K, ∑ s, ∑ a, if ω ∈ att k s a κ then F k s a κ ω else 0 := by
    intro F ω κ hκ
    rw [← sum_fin_prod K (fun k s a => if ω ∈ att k s a κ then F k s a κ ω else 0)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hω : ω ∈ att i.1 i.2.1 i.2.2 κ
    · rw [indicator_of_mem ((hmemK i κ ω hκ).2 hω), if_pos hω]
    · rw [indicator_of_notMem (fun h => hω ((hmemK i κ ω hκ).1 h)), if_neg hω]
  have hc'eq : ∀ i κ ω, ω ∈ att' i κ → c' i κ ω = c i.1 i.2.1 i.2.2 κ ω := by
    intro i κ ω hω
    simp only [c', if_pos ((hmem i κ ω).1 hω).1.1]
  refine ⟨fun hyp => ?_, fun hyp => ?_⟩
  · refine le_trans (le_of_eq ?_) (h8.1 ?_)
    · congr 1
      ext ω
      simp only [mem_ofPred_eq]
      rw [Finset.sum_congr rfl (fun κ hκ => (hterm (fun k s a κ ω =>
        c k s a κ ω * (1 - I k s a κ ω / ((1 - ε k s a ω) * pr k s a ω))) ω κ
          (Finset.mem_range.1 hκ)).symm)]
      refine iff_of_eq (congrArg _ (Finset.sum_congr rfl (fun κ _ =>
        Finset.sum_congr rfl (fun i _ => ?_))))
      by_cases hω : ω ∈ att' i κ
      · rw [indicator_of_mem hω, indicator_of_mem hω, hc'eq i κ ω hω]
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
    · intro i κ ω hω
      obtain ⟨⟨-, hκ⟩, h1, h2⟩ := (hmem i κ ω).1 hω
      rw [hc'eq i κ ω hω]
      exact hyp _ _ _ κ ω hκ ⟨h1, h2⟩
  · refine le_trans (le_of_eq ?_) (h8.2 ?_)
    · congr 1
      ext ω
      simp only [mem_ofPred_eq]
      rw [Finset.sum_congr rfl (fun κ hκ => (hterm (fun k s a κ ω =>
        c k s a κ ω * (I k s a κ ω / ((1 + ε k s a ω) * pr k s a ω) - 1)) ω κ
          (Finset.mem_range.1 hκ)).symm)]
      refine iff_of_eq (congrArg _ (Finset.sum_congr rfl (fun κ _ =>
        Finset.sum_congr rfl (fun i _ => ?_))))
      by_cases hω : ω ∈ att' i κ
      · rw [indicator_of_mem hω, indicator_of_mem hω, hc'eq i κ ω hω]
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
    · intro i κ ω hω
      obtain ⟨⟨-, hκ⟩, h1, h2⟩ := (hmem i κ ω).1 hω
      rw [hc'eq i κ ω hω]
      have := hyp _ _ _ κ ω hκ ⟨h1, h2⟩
      linarith
