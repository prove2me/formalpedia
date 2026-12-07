-- Prove2me | solution 1 for CityOkamoto.okamoto_active_security
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:27:05.274358+00:00
-- url     : https://prove2.me/submissions/540295e3-c8e1-4c14-9427-203df9d9e9d8

import Mathlib
import Definitions.hex_81.hex_cb.Def_CityOkamoto

open scoped ENNReal
open CryptologyCity CityOkamoto

namespace OkaPfAA

variable {G : Type*} [Group G] {g : G} {p : ℕ}

lemma gpow_add [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← pow_mod_orderOf, hg]

lemma gpow_mul [NeZero p] (hg : orderOf g = p) (a b : ZMod p) :
    (g ^ a.val) ^ b.val = g ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul]
  conv_lhs => rw [← pow_mod_orderOf, hg]

lemma gpow_neg [NeZero p] (hg : orderOf g = p) (a : ZMod p) : g ^ (-a).val = (g ^ a.val)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← gpow_add hg, neg_add_cancel, ZMod.val_zero, pow_zero]

lemma exists_gpow [NeZero p] (hg : IsCyclicGroupOfOrder g p) (h : G) :
    ∃ w : ZMod p, h = g ^ w.val := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg.generates h)
  refine ⟨(k : ZMod p), ?_⟩
  rw [← zpow_natCast, ZMod.val_intCast, ← zpow_mod_orderOf, hg.orderOf_eq]

lemma map_uniform_of_bijective {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {f : α → β} (hf : Function.Bijective f) :
    (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  classical
  let e := Equiv.ofBijective f hf
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · have hb : f (e.symm b) = b := e.apply_symm_apply b
    simp [PMF.uniformOfFintype_apply, Fintype.card_congr e, hb]
  · intro a ha
    have : b ≠ f a := fun h => ha (by rw [h]; exact (e.symm_apply_apply a).symm)
    simp [this]

lemma bind_reparam {α β : Type*} [Fintype α] [Nonempty α] {σ : α → α}
    (hσ : Function.Bijective σ) (f : α → PMF β) :
    (PMF.uniformOfFintype α).bind f = (PMF.uniformOfFintype α).bind (fun a => f (σ a)) := by
  conv_lhs => rw [← map_uniform_of_bijective hσ]
  rw [PMF.bind_map]; rfl


lemma gpow_injective [NeZero p] (hg : orderOf g = p) :
    Function.Injective fun z : ZMod p => g ^ z.val := by
  intro a b hab
  apply ZMod.val_injective
  refine pow_injOn_Iio_orderOf ?_ ?_ hab <;> simp [Set.mem_Iio, hg, ZMod.val_lt]

lemma two_mul_le_sq_add_sq {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  have : (2 * (a * b) : NNReal) ≤ a ^ 2 + b ^ 2 := by
    rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]
  exact_mod_cast this

/-- Jensen for `t ↦ t²` over a `PMF`, for `[0, 1]`-valued functions. -/
lemma sq_tsum_le {Ω : Type*} (ν : PMF Ω) (s : Ω → ℝ≥0∞) (hs : ∀ ω, s ω ≤ 1) :
    (∑' ω, ν ω * s ω) ^ 2 ≤ ∑' ω, ν ω * s ω ^ 2 := by
  have hsum : ∑' ω, ν ω = 1 := ν.tsum_coe
  have hfin : ∀ ω, s ω ≠ ⊤ := fun ω => ne_top_of_le_ne_top ENNReal.one_ne_top (hs ω)
  have hL : (∑' ω, ν ω * s ω) ^ 2 = ∑' ω, ∑' ω', ν ω * ν ω' * (s ω * s ω') := by
    rw [sq, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ω => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun ω' => by ring
  have hR1 : ∑' ω, ν ω * s ω ^ 2 = ∑' ω, ∑' ω', ν ω * ν ω' * s ω ^ 2 := by
    refine tsum_congr fun ω => ?_
    rw [show (fun ω' => ν ω * ν ω' * s ω ^ 2) = fun ω' => ν ω * s ω ^ 2 * ν ω' from
      funext fun ω' => by ring, ENNReal.tsum_mul_left, hsum, mul_one]
  have hR2 : ∑' ω, ν ω * s ω ^ 2 = ∑' ω, ∑' ω', ν ω * ν ω' * s ω' ^ 2 := by
    rw [hR1, ENNReal.tsum_comm]
    exact tsum_congr fun ω => tsum_congr fun ω' => by ring
  have h2 : (2 : ℝ≥0∞) * (∑' ω, ν ω * s ω) ^ 2 ≤ 2 * ∑' ω, ν ω * s ω ^ 2 := by
    calc (2 : ℝ≥0∞) * (∑' ω, ν ω * s ω) ^ 2
        = ∑' ω, ∑' ω', ν ω * ν ω' * (2 * (s ω * s ω')) := by
          rw [hL, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun ω => by
            rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun ω' => by ring
      _ ≤ ∑' ω, ∑' ω', ν ω * ν ω' * (s ω ^ 2 + s ω' ^ 2) :=
          ENNReal.tsum_le_tsum fun ω => ENNReal.tsum_le_tsum fun ω' =>
            by gcongr; exact two_mul_le_sq_add_sq (hfin ω) (hfin ω')
      _ = ∑' ω, ν ω * s ω ^ 2 + ∑' ω, ν ω * s ω ^ 2 := by
          nth_rewrite 2 [hR2]
          rw [hR1, ← ENNReal.tsum_add]
          exact tsum_congr fun ω => by rw [← ENNReal.tsum_add]; exact tsum_congr fun ω' => by ring
      _ = 2 * ∑' ω, ν ω * s ω ^ 2 := by rw [two_mul]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- The counting step of the Reset Lemma: with `k = 1/|C|` and `s = k Σ_{e ∈ C} f(e)`,
`s² ≤ k² Σ_{e ≠ e'} f(e) f(e') + k s`. -/
lemma pair_bound {ι : Type*} [DecidableEq ι] (C : Finset ι) (f : ι → ℝ≥0∞) (hf : ∀ e, f e ≤ 1) :
    (∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f e) ^ 2 ≤
      (∑ e ∈ C, ∑ e' ∈ C, (C.card : ℝ≥0∞)⁻¹ * (C.card : ℝ≥0∞)⁻¹ *
        (if e ≠ e' then f e * f e' else 0)) +
      (C.card : ℝ≥0∞)⁻¹ * ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f e := by
  set k := (C.card : ℝ≥0∞)⁻¹
  rw [sq, Finset.sum_mul_sum]
  calc ∑ e ∈ C, ∑ e' ∈ C, k * f e * (k * f e')
      = ∑ e ∈ C, ∑ e' ∈ C, (k * k * (if e ≠ e' then f e * f e' else 0) +
          (if e = e' then k * k * (f e * f e') else 0)) := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
        by_cases h : e = e'
        · subst h; simp only [ne_eq, not_true_eq_false, if_false, mul_zero, zero_add, if_true]; ring
        · simp only [ne_eq, h, not_false_eq_true, if_true, if_false, add_zero]; ring
    _ = (∑ e ∈ C, ∑ e' ∈ C, k * k * (if e ≠ e' then f e * f e' else 0)) +
          ∑ e ∈ C, k * k * (f e * f e) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos he]
    _ ≤ _ := by
        gcongr
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        calc k * k * (f e * f e) = k * (k * (f e * f e)) := by ring
          _ ≤ k * (k * (f e * 1)) := by gcongr; exact hf e
          _ = k * (k * f e) := by rw [mul_one]

lemma pure_true (b : Bool) : (PMF.pure b) true = if b then 1 else 0 := by
  cases b <;> simp

lemma bind_finset_eq_sum {α β : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → PMF β) (b : β) :
    (PMF.uniformOfFinset s hs).bind f b = ∑ a ∈ s, (s.card : ℝ≥0∞)⁻¹ * f a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun a ha => by rw [PMF.uniformOfFinset_apply_of_mem hs ha]
  · intro a ha; rw [PMF.uniformOfFinset_apply_of_notMem hs ha, zero_mul]


variable {St : Type*} [DecidableEq G]

/-- Common prefix: `w, x₁, x₂ ← ℤ_p`, active phase, commit. -/
noncomputable def resetPrefix (g : G) (p : ℕ) [NeZero p]
    (A : OkamotoActiveImpersonator G p St) : PMF (ZMod p × ZMod p × ZMod p × (G × St)) :=
  (PMF.uniformOfFintype (ZMod p)).bind fun w =>
    (PMF.uniformOfFintype (ZMod p)).bind fun x₁ =>
      (PMF.uniformOfFintype (ZMod p)).bind fun x₂ =>
        ((okaView g (g ^ w.val) x₁ x₂ A).bind A.commit).map fun aSt => (w, x₁, x₂, aSt)

/-- Acceptance of a response in the impersonation phase from prefix `ω`. -/
def accω (g : G) (ω : ZMod p × ZMod p × ZMod p × (G × St)) (e : ZMod p)
    (z : ZMod p × ZMod p) : Bool :=
  okamotoAccepts g (g ^ ω.1.val) (g ^ ω.2.1.val * (g ^ ω.1.val) ^ ω.2.2.1.val) ω.2.2.2.1 e z.1 z.2

lemma game_eq [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (A : OkamotoActiveImpersonator G p St) :
    okaActiveGame g p C hC A = (resetPrefix g p A).bind fun ω =>
      (PMF.uniformOfFinset C hC).bind fun e => (A.respond ω.2.2.2.2 e).bind fun z =>
        PMF.pure (accω g ω e z) := by
  unfold okaActiveGame resetPrefix accω
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

lemma fork_eq [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (A : OkamotoActiveImpersonator G p St) :
    okaForkGame g p C hC A = (resetPrefix g p A).bind fun ω =>
      (PMF.uniformOfFinset C hC).bind fun e => (PMF.uniformOfFinset C hC).bind fun e' =>
        (A.respond ω.2.2.2.2 e).bind fun z => (A.respond ω.2.2.2.2 e').bind fun z' =>
          PMF.pure (decide (accω g ω e z = true ∧ accω g ω e' z' = true ∧ e ≠ e')) := by
  unfold okaForkGame resetPrefix okaRewind accω
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
  congr; funext w; congr; funext x₁; congr; funext x₂; congr; funext st; congr; funext aSt
  congr; funext e; congr; funext e'; congr; funext z; congr; funext z'
  congr 1
  split_ifs with h <;> simp [h]

lemma pair_ge (A : OkamotoActiveImpersonator G p St) (ω : ZMod p × ZMod p × ZMod p × (G × St))
    (e e' : ZMod p) (hne : e ≠ e') :
    (A.respond ω.2.2.2.2 e).bind (fun z => PMF.pure (accω g ω e z)) true *
      (A.respond ω.2.2.2.2 e').bind (fun z => PMF.pure (accω g ω e' z)) true ≤
    (A.respond ω.2.2.2.2 e).bind (fun z => (A.respond ω.2.2.2.2 e').bind fun z' =>
      PMF.pure (decide (accω g ω e z = true ∧ accω g ω e' z' = true ∧ e ≠ e'))) true := by
  simp only [PMF.bind_apply, pure_true]
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [mul_assoc]
  gcongr
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z' => ?_
  by_cases h1 : accω g ω e z = true
  · by_cases h2 : accω g ω e' z' = true
    · simp [h1, h2, hne]
    · simp [h2]
  · simp [h1]

theorem okamoto_reset [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (A : OkamotoActiveImpersonator G p St) :
    (okaActiveAdv g p C hC A).toReal ^ 2 - (okaActiveAdv g p C hC A).toReal / C.card ≤
      (okaForkGame g p C hC A true).toReal := by
  set ν := resetPrefix g p A
  let f : ZMod p × ZMod p × ZMod p × (G × St) → ZMod p → ℝ≥0∞ := fun ω e =>
    (A.respond ω.2.2.2.2 e).bind (fun z => PMF.pure (accω g ω e z)) true
  have hf : ∀ ω e, f ω e ≤ 1 := fun _ _ => PMF.coe_le_one _ _
  let s : ZMod p × ZMod p × ZMod p × (G × St) → ℝ≥0∞ := fun ω =>
    (PMF.uniformOfFinset C hC).bind (fun e => (A.respond ω.2.2.2.2 e).bind fun z =>
      PMF.pure (accω g ω e z)) true
  have hs1 : ∀ ω, s ω ≤ 1 := fun _ => PMF.coe_le_one _ _
  have hsω : ∀ ω, s ω = ∑ e ∈ C, (C.card : ℝ≥0∞)⁻¹ * f ω e := fun ω => bind_finset_eq_sum _ _ _ _
  let P : ZMod p × ZMod p × ZMod p × (G × St) → ℝ≥0∞ := fun ω => ∑ e ∈ C, ∑ e' ∈ C,
    (C.card : ℝ≥0∞)⁻¹ * (C.card : ℝ≥0∞)⁻¹ * (if e ≠ e' then f ω e * f ω e' else 0)
  have hε : okaActiveAdv g p C hC A = ∑' ω, ν ω * s ω := by
    rw [okaActiveAdv, game_eq, PMF.bind_apply]
  have hD : ∑' ω, ν ω * P ω ≤ okaForkGame g p C hC A true := by
    rw [fork_eq, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun ω => ?_
    gcongr
    simp only [bind_finset_eq_sum, P]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e' _ => ?_
    split_ifs with h
    · rw [mul_assoc]
      gcongr
      exact pair_ge A ω e e' h
    · simp
  have key : (∑' ω, ν ω * s ω) ^ 2 ≤
      okaForkGame g p C hC A true + (C.card : ℝ≥0∞)⁻¹ * ∑' ω, ν ω * s ω := by
    calc (∑' ω, ν ω * s ω) ^ 2 ≤ ∑' ω, ν ω * s ω ^ 2 := sq_tsum_le ν s hs1
      _ ≤ ∑' ω, ν ω * (P ω + (C.card : ℝ≥0∞)⁻¹ * s ω) := by
          refine ENNReal.tsum_le_tsum fun ω => ?_
          gcongr
          rw [hsω ω]
          exact pair_bound C (f ω) (hf ω)
      _ = ∑' ω, ν ω * P ω + (C.card : ℝ≥0∞)⁻¹ * ∑' ω, ν ω * s ω := by
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          exact tsum_congr fun ω => by ring
      _ ≤ _ := by gcongr
  rw [← hε] at key
  have hε1 : okaActiveAdv g p C hC A ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hD1 : okaForkGame g p C hC A true ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hk : (C.card : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hC.card_pos.ne')
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD1, ENNReal.mul_ne_top hk hε1⟩) key
  rw [ENNReal.toReal_pow, ENNReal.toReal_add hD1 (ENNReal.mul_ne_top hk hε1), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
  rw [div_eq_mul_inv]
  linarith

lemma session_canon [NeZero p] (ho : orderOf g = p) (w x₁ x₂ : ZMod p)
    (A : OkamotoActiveImpersonator G p St) (st : St) :
    okaSession g (g ^ w.val) x₁ x₂ A st =
      (PMF.uniformOfFintype (ZMod p)).bind fun c =>
        (A.challenge st (g ^ c.val)).bind fun eSt =>
          (PMF.uniformOfFintype (ZMod p)).bind fun s =>
            A.receive eSt.2 (c - w * s + eSt.1 * (x₁ + w * x₂), s) := by
  unfold okaSession
  rw [PMF.bind_comm]
  have h1 : ∀ r₂ : ZMod p, ((PMF.uniformOfFintype (ZMod p)).bind fun r₁ =>
      (A.challenge st (g ^ r₁.val * (g ^ w.val) ^ r₂.val)).bind fun eSt =>
        A.receive eSt.2 (r₁ + eSt.1 * x₁, r₂ + eSt.1 * x₂)) =
      (PMF.uniformOfFintype (ZMod p)).bind fun c =>
      (A.challenge st (g ^ c.val)).bind fun eSt =>
        A.receive eSt.2 (c - w * r₂ + eSt.1 * x₁, r₂ + eSt.1 * x₂) := by
    intro r₂
    rw [bind_reparam (Equiv.addRight (-(w * r₂))).bijective]
    congr 1; funext c
    simp only [Equiv.coe_addRight, gpow_mul ho, ← gpow_add ho]
    congr 2
    · congr 2; ring
    · funext eSt; congr 2; ring
  simp_rw [h1]
  rw [PMF.bind_comm]
  congr 1; funext c
  rw [PMF.bind_comm]
  congr 1; funext eSt
  rw [bind_reparam (Equiv.addRight (-(eSt.1 * x₂))).bijective]
  congr 1; funext s
  simp only [Equiv.coe_addRight]
  congr 2 <;> ring

theorem okamoto_wi [NeZero p] (hg : IsCyclicGroupOfOrder g p) (g₂ : G) (x₁ x₂ y₁ y₂ : ZMod p)
    (hxy : g ^ x₁.val * g₂ ^ x₂.val = g ^ y₁.val * g₂ ^ y₂.val)
    (A : OkamotoActiveImpersonator G p St) :
    okaView g g₂ x₁ x₂ A = okaView g g₂ y₁ y₂ A := by
  have ho := hg.orderOf_eq
  obtain ⟨w, rfl⟩ := exists_gpow hg g₂
  have hu : x₁ + w * x₂ = y₁ + w * y₂ := by
    have := hxy
    simp only [gpow_mul ho, ← gpow_add ho] at this
    have := gpow_injective ho this
    linear_combination this
  have hs : okaSession g (g ^ w.val) x₁ x₂ A = okaSession g (g ^ w.val) y₁ y₂ A := by
    funext st; rw [session_canon ho, session_canon ho, hu]
  have hk : ∀ k, okaSessions g (g ^ w.val) x₁ x₂ A k = okaSessions g (g ^ w.val) y₁ y₂ A k := by
    intro k; induction k with
    | zero => funext st; rfl
    | succ k ih => funext st; simp only [okaSessions, ih, hs]
  unfold okaView
  rw [hxy, hk]


theorem okamoto_special_soundness [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p)
    (g₂ X A : G) (e z₁ z₂ e' z₁' z₂' : ZMod p)
    (h₁ : okamotoAccepts g g₂ X A e z₁ z₂ = true) (h₂ : okamotoAccepts g g₂ X A e' z₁' z₂' = true)
    (hne : e ≠ e') :
    X = g ^ ((z₁ - z₁') * (e - e')⁻¹).val * g₂ ^ ((z₂ - z₂') * (e - e')⁻¹).val := by
  obtain ⟨w, rfl⟩ := exists_gpow hg g₂
  obtain ⟨u, rfl⟩ := exists_gpow hg X
  obtain ⟨v, rfl⟩ := exists_gpow hg A
  simp only [okamotoAccepts, decide_eq_true_eq, gpow_mul hg.orderOf_eq,
    ← gpow_add hg.orderOf_eq] at h₁ h₂ ⊢
  have e₁ := gpow_injective hg.orderOf_eq h₁
  have e₂ := gpow_injective hg.orderOf_eq h₂
  have hd : e - e' ≠ 0 := sub_ne_zero.2 hne
  have hd' : (e - e') * (e - e')⁻¹ = 1 := mul_inv_cancel₀ hd
  congr 2
  linear_combination (-(e - e')⁻¹) * (e₁ - e₂) - u * hd'

/-- The output map of `okaRed`. -/
def outF (x₁ x₂ : ZMod p) (o : Option (ZMod p × ZMod p)) : ZMod p :=
  match o with
  | some y => if y.2 ≠ x₂ then (x₁ - y.1) * (y.2 - x₂)⁻¹ else 0
  | none => 0

lemma rewind_support [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (A : OkamotoActiveImpersonator G p St) (W X : G) (st : St)
    (y : ZMod p × ZMod p) (hy : some y ∈ (okaRewind g W X C hC A st).support) :
    X = g ^ y.1.val * W ^ y.2.val := by
  simp only [okaRewind, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hy
  obtain ⟨aSt, -, e, -, e', -, z, -, z', -, h⟩ := hy
  split_ifs at h with hc
  · obtain ⟨h1, h2, hne⟩ := hc
    cases h
    exact okamoto_special_soundness hg W X aSt.1 e z.1 z.2 e' z'.1 z'.2 h1 h2 hne

/-- Reparametrize `x₁ = u - w x₂`. -/
lemma reparam_x [NeZero p] {β : Type*} (w : ZMod p) (F : ZMod p → ZMod p → PMF β) :
    ((PMF.uniformOfFintype (ZMod p)).bind fun x₁ =>
      (PMF.uniformOfFintype (ZMod p)).bind fun x₂ => F x₁ x₂) =
    (PMF.uniformOfFintype (ZMod p)).bind fun u =>
      (PMF.uniformOfFintype (ZMod p)).bind fun x₂ => F (u - w * x₂) x₂ := by
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  congr 1; funext x₂
  rw [bind_reparam (Equiv.addRight (-(w * x₂))).bijective]
  simp only [Equiv.coe_addRight, sub_eq_add_neg]

lemma pk_eq [NeZero p] (ho : orderOf g = p) (w u x₂ : ZMod p) :
    g ^ (u - w * x₂).val * (g ^ w.val) ^ x₂.val = g ^ u.val := by
  rw [gpow_mul ho, ← gpow_add ho]; congr 2; ring

/-- Per-instance DLOG success after reparametrization. -/
noncomputable def Dwu [NeZero p] (g : G) (C : Finset (ZMod p)) (hC : C.Nonempty)
    (A : OkamotoActiveImpersonator G p St) (w u : ZMod p) : PMF Bool :=
  (PMF.uniformOfFintype (ZMod p)).bind fun x₂ =>
    (okaView g (g ^ w.val) u 0 A).bind fun st =>
      (okaRewind g (g ^ w.val) (g ^ u.val) C hC A st).bind fun o =>
        PMF.pure (decide (outF (u - w * x₂) x₂ o = w))

/-- Per-instance forking after reparametrization. -/
noncomputable def Fwu [NeZero p] (g : G) (C : Finset (ZMod p)) (hC : C.Nonempty)
    (A : OkamotoActiveImpersonator G p St) (w u : ZMod p) : PMF Bool :=
  (okaView g (g ^ w.val) u 0 A).bind fun st =>
    (okaRewind g (g ^ w.val) (g ^ u.val) C hC A st).map Option.isSome

lemma dlog_eq [NeZero p] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (A : OkamotoActiveImpersonator G p St) :
    dlogGame g p (okaRed g p C hC A) = (PMF.uniformOfFintype (ZMod p)).bind fun w =>
      (PMF.uniformOfFintype (ZMod p)).bind fun u => Dwu g C hC A w u := by
  have ho := hg.orderOf_eq
  have e1 : dlogGame g p (okaRed g p C hC A) = (PMF.uniformOfFintype (ZMod p)).bind fun w =>
      (PMF.uniformOfFintype (ZMod p)).bind fun x₁ => (PMF.uniformOfFintype (ZMod p)).bind
        fun x₂ => (okaView g (g ^ w.val) x₁ x₂ A).bind fun st =>
          (okaRewind g (g ^ w.val) (g ^ x₁.val * (g ^ w.val) ^ x₂.val) C hC A st).bind fun o =>
            PMF.pure (decide (outF x₁ x₂ o = w)) := by
    unfold dlogGame okaRed
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rfl
  rw [e1]
  congr 1; funext w
  rw [reparam_x w]
  congr 1; funext u
  unfold Dwu
  congr 1; funext x₂
  rw [okamoto_wi hg (g ^ w.val) (u - w * x₂) x₂ u 0 (by rw [pk_eq ho]; simp),
    pk_eq ho]

lemma fork_eq' [NeZero p] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (A : OkamotoActiveImpersonator G p St) :
    okaForkGame g p C hC A = (PMF.uniformOfFintype (ZMod p)).bind fun w =>
      (PMF.uniformOfFintype (ZMod p)).bind fun u => Fwu g C hC A w u := by
  have ho := hg.orderOf_eq
  unfold okaForkGame
  congr 1; funext w
  rw [reparam_x w]
  congr 1; funext u
  conv_rhs => rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod p)) (Fwu g C hC A w u)]
  congr 1; funext x₂
  unfold Fwu
  rw [okamoto_wi hg (g ^ w.val) (u - w * x₂) x₂ u 0 (by rw [pk_eq ho]; simp),
    pk_eq ho]

/-- `Pr_{x₂ ← ℤ_p}[x₂ ≠ y₂] = (p - 1)/p`. -/
lemma prob_ne [NeZero p] (y₂ : ZMod p) :
    ∑' x₂ : ZMod p, PMF.uniformOfFintype (ZMod p) x₂ * (if x₂ ≠ y₂ then 1 else 0) =
      ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
  classical
  rw [tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, ZMod.card, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card]

lemma D_ge [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (A : OkamotoActiveImpersonator G p St) (w u : ZMod p) :
    ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ * Fwu g C hC A w u true ≤ Dwu g C hC A w u true := by
  have ho := hg.orderOf_eq
  set κ := ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹
  set V := okaView g (g ^ w.val) u 0 A
  set R := fun st => okaRewind g (g ^ w.val) (g ^ u.val) C hC A st
  let H : Option (ZMod p × ZMod p) → ℝ≥0∞ := fun o =>
    ∑' x₂ : ZMod p, PMF.uniformOfFintype (ZMod p) x₂ *
      PMF.pure (decide (outF (u - w * x₂) x₂ o = w)) true
  have hM : ∀ st, (R st).map Option.isSome true =
      ∑' o, R st o * (if o.isSome then 1 else 0) := by
    intro st; rw [PMF.map_apply]; refine tsum_congr fun o => ?_; cases o <;> simp
  have hper : ∀ st o, R st o * (κ * (if o.isSome then 1 else 0)) ≤ R st o * H o := by
    intro st o
    by_cases h0 : R st o = 0
    · simp [h0]
    cases o with
    | none => simp
    | some y =>
      have hX := rewind_support hg C hC A (g ^ w.val) (g ^ u.val) st y
        ((PMF.mem_support_iff _ _).2 h0)
      simp only [gpow_mul ho, ← gpow_add ho] at hX
      have hu := gpow_injective ho hX
      simp only [Option.isSome_some, if_true, mul_one]
      gcongr
      rw [show κ = _ from (prob_ne y.2).symm]
      refine ENNReal.tsum_le_tsum fun x₂ => ?_
      gcongr
      split_ifs with hne
      · have hy : y.2 - x₂ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
        have hd : (y.2 - x₂) * (y.2 - x₂)⁻¹ = 1 := mul_inv_cancel₀ hy
        have : outF (u - w * x₂) x₂ (some y) = w := by
          simp only [outF, ne_eq, Ne.symm hne, not_false_eq_true, if_true]
          linear_combination (y.2 - x₂)⁻¹ * hu + w * hd
        simp [this]
      · exact bot_le
  calc κ * Fwu g C hC A w u true = ∑' st, V st * ∑' o, R st o * (κ * (if o.isSome then 1 else 0)) := by
        unfold Fwu; rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun st => ?_
        rw [hM, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun o => by ring
    _ ≤ ∑' st, V st * ∑' o, R st o * H o :=
        ENNReal.tsum_le_tsum fun st => mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun o => hper st o)
    _ = Dwu g C hC A w u true := by
        unfold Dwu; rw [PMF.bind_apply]
        simp only [PMF.bind_apply, H]
        simp_rw [← ENNReal.tsum_mul_left]
        symm
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun st => ?_
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun o => ?_
        exact tsum_congr fun x₂ => by ring

theorem okamoto_active_security [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p)
    (C : Finset (ZMod p)) (hC : C.Nonempty) (A : OkamotoActiveImpersonator G p St) :
    (1 - 1 / (p : ℝ)) *
        ((okaActiveAdv g p C hC A).toReal ^ 2 - (okaActiveAdv g p C hC A).toReal / C.card) ≤
      (dlogAdv g p (okaRed g p C hC A)).toReal := by
  set κ := ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹
  have hle : κ * okaForkGame g p C hC A true ≤ dlogAdv g p (okaRed g p C hC A) := by
    rw [dlogAdv, dlog_eq hg, fork_eq' hg, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun u => ?_
    calc κ * ((PMF.uniformOfFintype (ZMod p)) w * ((PMF.uniformOfFintype (ZMod p)) u *
          Fwu g C hC A w u true))
        = (PMF.uniformOfFintype (ZMod p)) w * ((PMF.uniformOfFintype (ZMod p)) u *
          (κ * Fwu g C hC A w u true)) := by ring
      _ ≤ _ := by gcongr; exact D_ge hg C hC A w u
  have hD1 : dlogAdv g p (okaRed g p C hC A) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hreal := ENNReal.toReal_mono hD1 hle
  rw [ENNReal.toReal_mul] at hreal
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hκ : κ.toReal = 1 - 1 / (p : ℝ) := by
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Nat.cast_sub hp]
    field_simp
    simp
  have h0 : 0 ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hp)]; exact_mod_cast hp
  rw [hκ] at hreal
  calc _ ≤ (1 - 1 / (p : ℝ)) * (okaForkGame g p C hC A true).toReal :=
        mul_le_mul_of_nonneg_left (okamoto_reset C hC A) h0
    _ ≤ _ := hreal

end OkaPfAA

open CityOkamoto CryptologyCity

theorem solution {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ)
    [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty)
    {St : Type*} (A : OkamotoActiveImpersonator G p St) :
    (1 - 1 / (p : ℝ)) *
        ((okaActiveAdv g p C hC A).toReal ^ 2 - (okaActiveAdv g p C hC A).toReal / C.card) ≤
      (dlogAdv g p (okaRed g p C hC A)).toReal :=
  OkaPfAA.okamoto_active_security hg C hC A

