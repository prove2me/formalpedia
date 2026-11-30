-- Prove2me | solution 1 for SampQueryLB.WarmSLC.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-28T03:55:31.015233+00:00
-- url     : https://prove2.me/submissions/c36d90ec-5dbb-4876-a834-2a03aab64b6c

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Definitions.hex_f2.hex_e5.Def_SampQueryLB_WarmSLC_Measurement

/-!
This file is assembled from the modules
  P2M.SampQueryLB.Tensor.Telescope
  P2M.SampQueryLB.Tensor.Slots
  P2M.SampQueryLB.Tensor.Groups
  P2M.SampQueryLB.Tensor.Angle
  P2M.SampQueryLB.Tensor.Levels
  P2M.SampQueryLB.Tensor.Cutoff
  P2M.SampQueryLB.Tensor.Feat
  P2M.SampQueryLB.Tensor.Defect
  P2M.SampQueryLB.Lemma58
  P2M.SampQueryLB.Family.Covariance
  P2M.SampQueryLB.Family.Smooth
  P2M.SampQueryLB.Family.Tangent
  P2M.SampQueryLB.Energy.Geom
  P2M.SampQueryLB.Gauss.Split
  P2M.SampQueryLB.Gauss.Run
  P2M.SampQueryLB.Gauss.Seq
  P2M.SampQueryLB.Gauss.SeqInd
  P2M.SampQueryLB.Gauss.Machine
  P2M.SampQueryLB.Gauss.OneDim
  P2M.SampQueryLB.Gauss.Core
  P2M.SampQueryLB.Energy.FieldMachine
  P2M.SampQueryLB.Energy.Replies
  P2M.SampQueryLB.Energy.Lift
  P2M.SampQueryLB.Energy.Replay
  P2M.SampQueryLB.Energy.Link
  P2M.SampQueryLB.Params
  P2M.SampQueryLB.Beta
  P2M.SampQueryLB.Thm6b
  P2M.SampQueryLB.Energy.Terminal
  P2M.SampQueryLB.Energy.Meas
  P2M.SampQueryLB.Gauss.Tails
  P2M.SampQueryLB.Energy.Seen
  P2M.SampQueryLB.Gauss.Unobs
  P2M.SampQueryLB.Energy.Prob
  P2M.SampQueryLB.Theorem6
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.SampQueryLB.Tensor.Telescope ====================

section

/-!
# A telescoping estimate for products of orthogonal projections

Used for the angle between two tensor subspaces (Zhou, Suzuki, arXiv:2611.05813, Appendix A,
Lemmas A.1 and A.2). Let `R_1, …, R_m` be orthogonal projections of a real inner product space, not
necessarily commuting, and `Π = (1 − R_1) ⋯ (1 − R_m)`. Then for all `X`, `Y`

`(⟨X, Y⟩ − ⟨X, Π Y⟩)² ≤ (Σ_g ‖R_g X‖²) (‖Y‖² − ‖Π Y‖²)`,

because `Y − Π Y = Σ_g R_g Π_{>g} Y` and `Σ_g ‖R_g Π_{>g} Y‖² = ‖Y‖² − ‖Π Y‖²` by Pythagoras for each
projection. In particular `⟨X, Y⟩² ≤ (Σ_g ‖R_g X‖²) ‖Y‖²` when `Π Y = 0` (`telescope_zero`), which
replaces the simultaneous diagonalization of commuting projections in Lemma A.2. Applied twice
(`two_level`) it also replaces the dual tensor of Lemma A.1.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An orthogonal projection, as an endomorphism: idempotent and symmetric. -/
structure IsProj (R : Module.End ℝ H) : Prop where
  idem : ∀ x, R (R x) = R x
  symm : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫

lemma IsProj.inner_self {R : Module.End ℝ H} (hR : IsProj R) (x y : H) :
    ⟪R x, R y⟫ = ⟪x, R y⟫ := by
  rw [hR.symm, hR.idem]

lemma IsProj.norm_sq {R : Module.End ℝ H} (hR : IsProj R) (y : H) :
    ‖y‖ ^ 2 = ‖R y‖ ^ 2 + ‖y - R y‖ ^ 2 := by
  have h0 : ⟪R y, y - R y⟫ = 0 := by
    rw [inner_sub_right, hR.inner_self y y, hR.symm y y, sub_self]
  have h1 : y = R y + (y - R y) := by abel
  calc ‖y‖ ^ 2 = ‖R y + (y - R y)‖ ^ 2 := by rw [← h1]
    _ = ‖R y‖ ^ 2 + ‖y - R y‖ ^ 2 := by rw [norm_add_sq_real, h0]; ring

lemma IsProj.norm_le {R : Module.End ℝ H} (hR : IsProj R) (y : H) : ‖R y‖ ≤ ‖y‖ := by
  have h := hR.norm_sq y
  have h1 : ‖R y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y - R y‖]
  exact le_of_sq_le_sq h1 (norm_nonneg _)

lemma IsProj.norm_sub_le {R : Module.End ℝ H} (hR : IsProj R) (y : H) : ‖y - R y‖ ≤ ‖y‖ := by
  have h := hR.norm_sq y
  have h1 : ‖y - R y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖R y‖]
  exact le_of_sq_le_sq h1 (norm_nonneg _)

/-- `(1 − R_1) ⋯ (1 − R_m)`. -/
def killOp (Rs : List (Module.End ℝ H)) : Module.End ℝ H := (Rs.map fun R => 1 - R).prod

lemma killOp_nil : killOp ([] : List (Module.End ℝ H)) = 1 := rfl

lemma killOp_cons (R : Module.End ℝ H) (Rs : List (Module.End ℝ H)) (y : H) :
    killOp (R :: Rs) y = killOp Rs y - R (killOp Rs y) := by
  simp [killOp, List.map_cons, List.prod_cons]

lemma add_sq_le_of_sq_le {d e p q u v : ℝ} (hd : d ^ 2 ≤ q * v) (he : e ^ 2 ≤ p * u)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (d + e) ^ 2 ≤ (p + q) * (u + v) := by
  have h1 : (d * e) ^ 2 ≤ ((p * v + q * u) / 2) ^ 2 := by
    have h2 : d ^ 2 * e ^ 2 ≤ q * v * (p * u) :=
      mul_le_mul hd he (sq_nonneg e) (mul_nonneg hq hv)
    nlinarith [sq_nonneg (p * v - q * u)]
  have h3 : |d * e| ≤ (p * v + q * u) / 2 :=
    abs_le_of_sq_le_sq h1 (by positivity)
  have h4 := (abs_le.1 h3).2
  nlinarith

/-- **The telescoping estimate.** -/
theorem telescope (Rs : List (Module.End ℝ H)) (hRs : ∀ R ∈ Rs, IsProj R) (X Y : H) :
    (⟪X, Y⟫ - ⟪X, killOp Rs Y⟫) ^ 2 ≤
        (Rs.map fun R => ‖R X‖ ^ 2).sum * (‖Y‖ ^ 2 - ‖killOp Rs Y‖ ^ 2) ∧
      ‖killOp Rs Y‖ ≤ ‖Y‖ := by
  induction Rs with
  | nil => simp [killOp_nil]
  | cons R Rs ih =>
    have hR : IsProj R := hRs R List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih fun R' hR' => hRs R' (List.mem_cons_of_mem _ hR')
    obtain ⟨Y', hY'⟩ : ∃ Y' : H, Y' = killOp Rs Y := ⟨_, rfl⟩
    rw [← hY'] at ih1 ih2
    rw [killOp_cons, ← hY']
    have hpy := hR.norm_sq Y'
    have hS : 0 ≤ (Rs.map fun R => ‖R X‖ ^ 2).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨R', _, rfl⟩ := List.mem_map.1 hx
        positivity
    have hv : 0 ≤ ‖Y‖ ^ 2 - ‖Y'‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg Y') ih2 2
      linarith
    have he : ⟪X, R Y'⟫ ^ 2 ≤ ‖R X‖ ^ 2 * ‖R Y'‖ ^ 2 := by
      rw [← hR.inner_self X Y', ← mul_pow]
      have h1 := abs_le.1 (abs_real_inner_le_norm (R X) (R Y'))
      exact sq_le_sq' h1.1 h1.2
    constructor
    · have e1 : ⟪X, Y⟫ - ⟪X, Y' - R Y'⟫ = (⟪X, Y⟫ - ⟪X, Y'⟫) + ⟪X, R Y'⟫ := by
        rw [inner_sub_right]; ring
      have e2 : ‖Y‖ ^ 2 - ‖Y' - R Y'‖ ^ 2 = ‖R Y'‖ ^ 2 + (‖Y‖ ^ 2 - ‖Y'‖ ^ 2) := by
        rw [hpy]; ring
      rw [e1, e2, List.map_cons, List.sum_cons]
      exact add_sq_le_of_sq_le ih1 he (sq_nonneg _) hS (sq_nonneg _) hv
    · exact (hR.norm_sub_le Y').trans ih2

/-- If the product of the complements annihilates `Y`, then
`⟨X, Y⟩² ≤ (Σ_g ‖R_g X‖²) ‖Y‖²`. -/
theorem telescope_zero (Rs : List (Module.End ℝ H)) (hRs : ∀ R ∈ Rs, IsProj R) (X Y : H)
    (hY : killOp Rs Y = 0) :
    ⟪X, Y⟫ ^ 2 ≤ (Rs.map fun R => ‖R X‖ ^ 2).sum * ‖Y‖ ^ 2 := by
  have h := (telescope Rs hRs X Y).1
  rw [hY, inner_zero_right, norm_zero] at h
  simpa using h

/-- **Two levels.** Each projection `R g` of a list comes with a second list `Ss g`. If `Y` is
annihilated by the complements of the `R g`, `X` by the complements of every `Ss g`, and
`‖S (R g) W‖ ≤ a ‖R g W‖` for `S` in `Ss g`, then `⟨X, Y⟩² ≤ N₂ N₁ a² ‖X‖² ‖Y‖²`, with `N₂`, `N₁`
bounds for the lengths of the lists. -/
theorem two_level {γ : Type*} (gs : List γ) (R : γ → Module.End ℝ H)
    (Ss : γ → List (Module.End ℝ H)) (hRs : ∀ g ∈ gs, IsProj (R g))
    (hSs : ∀ g ∈ gs, ∀ S ∈ Ss g, IsProj S) {a : ℝ}
    (hdecay : ∀ g ∈ gs, ∀ S ∈ Ss g, ∀ W : H, ‖S (R g W)‖ ≤ a * ‖R g W‖) {N₁ N₂ : ℕ}
    (hN₁ : ∀ g ∈ gs, (Ss g).length ≤ N₁) (hN₂ : gs.length ≤ N₂) (X Y : H)
    (hY : killOp (gs.map R) Y = 0) (hX : ∀ g ∈ gs, killOp (Ss g) X = 0) :
    ⟪X, Y⟫ ^ 2 ≤ (N₂ : ℝ) * N₁ * a ^ 2 * ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
  have hone : ∀ g ∈ gs, ‖R g X‖ ^ 2 ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 := by
    intro g hg
    have hRp := hRs g hg
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖R g X‖ ^ 2 := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have h1 := telescope_zero (Ss g) (hSs g hg) (R g X) X (hX g hg)
    have h2 : ⟪R g X, X⟫ = t := by
      rw [ht, hRp.symm X X, ← hRp.inner_self X X, real_inner_self_eq_norm_sq]
    have h3 : ((Ss g).map fun S => ‖S (R g X)‖ ^ 2).sum ≤ (N₁ : ℝ) * (a ^ 2 * t) := by
      have h4 : ∀ x ∈ (Ss g).map (fun S => ‖S (R g X)‖ ^ 2), x ≤ a ^ 2 * t := by
        intro x hx
        obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hx
        have h5 := hdecay g hg S hS X
        have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        rw [mul_pow, ← ht] at h6
        exact h6
      have h7 := List.sum_le_card_nsmul _ _ h4
      rw [List.length_map, nsmul_eq_mul] at h7
      have h8 : ((Ss g).length : ℝ) * (a ^ 2 * t) ≤ (N₁ : ℝ) * (a ^ 2 * t) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN₁ g hg) (by positivity)
      exact h7.trans h8
    rw [h2] at h1
    have h9 : t ^ 2 ≤ (N₁ : ℝ) * (a ^ 2 * t) * ‖X‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
    rw [← ht]
    rcases eq_or_lt_of_le ht0 with h0 | hpos
    · rw [← h0]; positivity
    · have h10 : t * t ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 * t := by nlinarith
      exact le_of_mul_le_mul_right h10 hpos
  have hproj : ∀ R' ∈ gs.map R, IsProj R' := by
    intro R' hR'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hR'
    exact hRs g hg
  have h1 := telescope_zero (gs.map R) hproj X Y hY
  have h2 : ((gs.map R).map fun R' => ‖R' X‖ ^ 2).sum ≤
      (N₂ : ℝ) * ((N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2) := by
    have h4 : ∀ x ∈ (gs.map R).map (fun R' => ‖R' X‖ ^ 2), x ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 := by
      intro x hx
      obtain ⟨R', hR', rfl⟩ := List.mem_map.1 hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hR'
      exact hone g hg
    have h7 := List.sum_le_card_nsmul _ _ h4
    rw [List.length_map, List.length_map, nsmul_eq_mul] at h7
    exact h7.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN₂) (by positivity))
  calc ⟪X, Y⟫ ^ 2 ≤ ((gs.map R).map fun R' => ‖R' X‖ ^ 2).sum * ‖Y‖ ^ 2 := h1
    _ ≤ (N₂ : ℝ) * ((N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2) * ‖Y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = _ := by ring

/-- If the projections of a list commute and the complements of two of them (at different
indices) already annihilate `Z`, then so does the product of all the complements. -/
lemma killOp_map_eq_zero {γ : Type*} [DecidableEq γ] (gs : List γ) (R : γ → Module.End ℝ H)
    (hcomm : ∀ g ∈ gs, ∀ g' ∈ gs, Commute (R g) (R g')) {g₁ g₂ : γ} (h₁ : g₁ ∈ gs)
    (h₂ : g₂ ∈ gs) (hne : g₁ ≠ g₂) (Z : H) (hZ : (1 - R g₁) ((1 - R g₂) Z) = 0) :
    killOp (gs.map R) Z = 0 := by
  have h₂' : g₂ ∈ gs.erase g₁ := (List.mem_erase_of_ne hne.symm).2 h₂
  have hperm : gs.Perm (((gs.erase g₁).erase g₂) ++ [g₁, g₂]) := by
    have p1 : gs.Perm (g₁ :: gs.erase g₁) := List.perm_cons_erase h₁
    have p2 : (gs.erase g₁).Perm (g₂ :: (gs.erase g₁).erase g₂) := List.perm_cons_erase h₂'
    have p3 : (g₁ :: gs.erase g₁).Perm (g₁ :: g₂ :: (gs.erase g₁).erase g₂) := p2.cons g₁
    have p4 : (g₁ :: g₂ :: (gs.erase g₁).erase g₂).Perm (((gs.erase g₁).erase g₂) ++ [g₁, g₂]) :=
      (List.perm_append_comm (l₁ := [g₁, g₂]) (l₂ := (gs.erase g₁).erase g₂))
    exact (p1.trans p3).trans p4
  have hpw : (gs.map fun g => 1 - R g).Pairwise Commute := by
    refine List.pairwise_of_forall_mem_list fun A hA B hB => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hA
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hB
    exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hcomm g hg g' hg'))
  have hprod : killOp (gs.map R) =
      ((((gs.erase g₁).erase g₂) ++ [g₁, g₂]).map fun g => 1 - R g).prod := by
    unfold killOp
    rw [List.map_map]
    exact List.Perm.prod_eq' (hperm.map _) hpw
  rw [hprod, List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Module.End.mul_apply, Module.End.mul_apply, hZ, map_zero]

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Slots ====================

section

/-!
# Projections acting on the slots of a tensor

A tensor of order `M` over `ℝ^n` is a function of a multi-index `ι : M → Fin n`. For a slot `m` and
vectors `a`, `b`, `slotOp m a b` is the rank-one operator `a bᵀ` acting on slot `m`:

`(slotOp m a b T)(ι) = a(ι m) Σ_c b(c) T(ι[m ↦ c])`.

Everything follows from one change of variables, the involution `(ι, c) ↦ (ι[m ↦ c], ι m)`
(`sum_swap`): the adjoint of `slotOp m a b` is `slotOp m b a`; operators at the same slot compose
like rank-one matrices; operators at different slots commute; and a pure tensor `⊗ v_m` is mapped
to `⟨b, v_m⟩` times the pure tensor with `v_m` replaced by `a`. For a unit vector `w`,
`slotOp m w w` is the orthogonal projection onto `w` in slot `m`, and `slotProd l w` is the
projection onto `⊗_{m ∈ l} w_m` in the slots of a list `l` without repetition. These are the
projections `R_{b,ν}` of the proof of Lemma A.2 of Zhou, Suzuki, arXiv:2611.05813 (p. 91).
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

variable {M : Type*} [Fintype M] [DecidableEq M] {n : ℕ}

/-- Tensors of order `M` over `ℝ^n`. -/
abbrev Ten (M : Type*) [Fintype M] [DecidableEq M] (n : ℕ) := EuclideanSpace ℝ (M → Fin n)

lemma inner_ten (T T' : Ten M n) : ⟪T, T'⟫ = ∑ ι, T ι * T' ι := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp [mul_comm]

/-- The change of variables `(ι, c) ↦ (ι[m ↦ c], ι m)`. -/
lemma sum_swap (m : M) (Ψ : (M → Fin n) → Fin n → ℝ) :
    ∑ ι, ∑ c, Ψ ι c = ∑ ι, ∑ c, Ψ (Function.update ι m c) (ι m) := by
  let e : (M → Fin n) × Fin n ≃ (M → Fin n) × Fin n :=
    { toFun := fun p => (Function.update p.1 m p.2, p.1 m)
      invFun := fun p => (Function.update p.1 m p.2, p.1 m)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Equiv.sum_comp e (fun p => Ψ p.1 p.2)).symm

/-- The rank-one operator `a bᵀ` acting on slot `m`. -/
def slotOp (m : M) (a b : Fin n → ℝ) : Module.End ℝ (Ten M n) where
  toFun T := WithLp.toLp 2 fun ι => a (ι m) * ∑ c, b c * T (Function.update ι m c)
  map_add' T T' := by
    ext ι
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r T := by
    ext ι
    simp [Finset.mul_sum, mul_left_comm]

lemma slotOp_apply (m : M) (a b : Fin n → ℝ) (T : Ten M n) (ι : M → Fin n) :
    slotOp m a b T ι = a (ι m) * ∑ c, b c * T (Function.update ι m c) := rfl

/-- The adjoint of `a bᵀ` is `b aᵀ`. -/
lemma slotOp_adjoint (m : M) (a b : Fin n → ℝ) (T T' : Ten M n) :
    ⟪slotOp m a b T, T'⟫ = ⟪T, slotOp m b a T'⟫ := by
  rw [inner_ten, inner_ten]
  have h1 : ∀ ι : M → Fin n, slotOp m a b T ι * T' ι =
      ∑ c, a (ι m) * b c * T (Function.update ι m c) * T' ι := by
    intro ι
    rw [slotOp_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  have h2 : ∀ ι : M → Fin n, T ι * slotOp m b a T' ι =
      ∑ c, a c * b (ι m) * T ι * T' (Function.update ι m c) := by
    intro ι
    rw [slotOp_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp_rw [h1, h2]
  rw [sum_swap m]
  simp

/-- Two operators at the same slot compose like rank-one matrices. -/
lemma slotOp_comp_same (m : M) (a b a' b' : Fin n → ℝ) (T : Ten M n) :
    slotOp m a b (slotOp m a' b' T) = (∑ c, b c * a' c) • slotOp m a b' T := by
  ext ι
  rw [PiLp.smul_apply, smul_eq_mul, slotOp_apply, slotOp_apply]
  have h : ∀ c : Fin n, b c * slotOp m a' b' T (Function.update ι m c) =
      b c * a' c * ∑ c', b' c' * T (Function.update ι m c') := by
    intro c
    rw [slotOp_apply]
    simp only [Function.update_self, Function.update_idem]
    ring
  simp_rw [h]
  rw [← Finset.sum_mul]
  ring

/-- Operators at different slots commute. -/
lemma slotOp_comm {m m' : M} (hne : m ≠ m') (a b a' b' : Fin n → ℝ) (T : Ten M n) :
    slotOp m a b (slotOp m' a' b' T) = slotOp m' a' b' (slotOp m a b T) := by
  ext ι
  rw [slotOp_apply, slotOp_apply]
  have h1 : ∀ c : Fin n, b c * slotOp m' a' b' T (Function.update ι m c) =
      ∑ c', a' (ι m') * (b c * b' c') *
        T (Function.update (Function.update ι m c) m' c') := by
    intro c
    rw [slotOp_apply, Function.update_of_ne hne.symm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  have h2 : ∀ c' : Fin n, b' c' * slotOp m a b T (Function.update ι m' c') =
      ∑ c, a (ι m) * (b c * b' c') *
        T (Function.update (Function.update ι m c) m' c') := by
    intro c'
    rw [slotOp_apply, Function.update_of_ne hne, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Function.update_comm hne.symm]
    ring
  simp_rw [h1, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => by ring

lemma slotOp_commute {m m' : M} (hne : m ≠ m') (a b a' b' : Fin n → ℝ) :
    Commute (slotOp (n := n) m a b) (slotOp m' a' b') :=
  LinearMap.ext fun T => slotOp_comm hne a b a' b' T

/-- `w` is a unit vector. -/
def IsUnitVec (w : Fin n → ℝ) : Prop := ∑ c, w c * w c = 1

/-- For a unit vector `w`, `w wᵀ` at slot `m` is an orthogonal projection. -/
lemma slotOp_isProj (m : M) {w : Fin n → ℝ} (hw : IsUnitVec w) :
    IsProj (slotOp (M := M) m w w) where
  idem T := by rw [slotOp_comp_same, hw, one_smul]
  symm T T' := slotOp_adjoint m w w T T'

lemma norm_sq_slotOp (m : M) (a : Fin n → ℝ) {b : Fin n → ℝ} (hb : IsUnitVec b) (Z : Ten M n) :
    ‖slotOp m a b Z‖ ^ 2 = (∑ c, a c * a c) * ‖slotOp m b b Z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, slotOp_adjoint, slotOp_comp_same, real_inner_smul_right,
    ← (slotOp_isProj m hb).inner_self Z Z, real_inner_self_eq_norm_sq]

/-- For unit vectors, `‖P_a P_b Z‖ = |⟨a, b⟩| ‖P_b Z‖` at one slot. -/
lemma norm_slotOp_slotOp (m : M) {a b : Fin n → ℝ} (ha : IsUnitVec a) (hb : IsUnitVec b)
    (Z : Ten M n) :
    ‖slotOp m a a (slotOp m b b Z)‖ = |∑ c, a c * b c| * ‖slotOp m b b Z‖ := by
  rw [slotOp_comp_same, norm_smul, Real.norm_eq_abs]
  congr 1
  have h := norm_sq_slotOp m a hb Z
  rw [ha, one_mul] at h
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))

/-! ## Pure tensors -/

/-- The pure tensor `⊗_m v_m`. -/
def pureT (v : M → Fin n → ℝ) : Ten M n := WithLp.toLp 2 fun ι => ∏ m, v m (ι m)

lemma pureT_apply (v : M → Fin n → ℝ) (ι : M → Fin n) : pureT v ι = ∏ m, v m (ι m) := rfl

lemma slotOp_pureT (m : M) (a b : Fin n → ℝ) (v : M → Fin n → ℝ) :
    slotOp m a b (pureT v) = (∑ c, b c * v m c) • pureT (Function.update v m a) := by
  ext ι
  rw [PiLp.smul_apply, smul_eq_mul, slotOp_apply]
  have h1 : ∀ c : Fin n, pureT v (Function.update ι m c) =
      v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := by
    intro c
    rw [pureT_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m' hm' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')]
  have h2 : pureT (Function.update v m a) ι =
      a (ι m) * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := by
    rw [pureT_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m' hm' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')]
  simp_rw [h1]
  rw [h2]
  have h3 : ∀ c : Fin n, b c * (v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m')) =
      b c * v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := fun c => by ring
  simp_rw [h3]
  rw [← Finset.sum_mul]
  ring

lemma inner_pureT (v v' : M → Fin n → ℝ) :
    ⟪pureT v, pureT v'⟫ = ∏ m, ∑ c, v m c * v' m c := by
  rw [inner_ten, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [pureT_apply, pureT_apply, Finset.prod_mul_distrib]

lemma norm_pureT {v : M → Fin n → ℝ} (hv : ∀ m, IsUnitVec (v m)) : ‖pureT v‖ = 1 := by
  have h : ‖pureT v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_pureT]
    exact Finset.prod_eq_one fun m _ => hv m
  have h0 : (0 : ℝ) ≤ ‖pureT v‖ := norm_nonneg _
  nlinarith

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Groups ====================

section

/-!
# Projections onto a pure tensor in a group of slots

`slotProd l w` is the composition of the one-slot projections onto `w_m`, `m ∈ l`: the orthogonal
projection onto `⊗_{m ∈ l} w_m` in the slots of `l`, tensored with the identity on the other slots
(the operators `R_{b,ν}` of the proof of Lemma A.2 of Zhou, Suzuki, arXiv:2611.05813, p. 91).

* `slotProd_isProj`: it is an orthogonal projection (for a list without repetition);
* `slotProd_commute`: projections for disjoint groups commute;
* `slotProd_pureT`: a pure tensor `⊗ v_m` is mapped to `Π_{m ∈ l} ⟨w_m, v_m⟩` times the pure tensor
  with the slots of `l` replaced by `w`;
* `norm_slotProd_of_fix`: on the range of a projection `slotProd g b` with `h ⊆ g`,
  `‖slotProd h a Z‖ = Π_{m ∈ h} |⟨a_m, b_m⟩| ‖Z‖`;
* `norm_sq_double_defect`: for two disjoint groups,
  `‖(1 − R₁)(1 − R₂) ⊗v‖² = (1 − θ₁²)(1 − θ₂²)`, which is of second order when `v` is close to `w`.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

variable {M : Type*} [Fintype M] [DecidableEq M] {n : ℕ}

/-- The projection onto `⊗_{m ∈ l} w_m` in the slots of the list `l`. -/
def slotProd (l : List M) (w : M → Fin n → ℝ) : Module.End ℝ (Ten M n) :=
  (l.map fun m => slotOp m (w m) (w m)).prod

lemma slotProd_nil (w : M → Fin n → ℝ) (T : Ten M n) : slotProd [] w T = T := rfl

lemma slotProd_cons (m : M) (l : List M) (w : M → Fin n → ℝ) (T : Ten M n) :
    slotProd (m :: l) w T = slotOp m (w m) (w m) (slotProd l w T) := by
  simp [slotProd]

lemma slotOp_commute_slotProd {m : M} {l : List M} (hm : m ∉ l) (a b : Fin n → ℝ)
    (w : M → Fin n → ℝ) : Commute (slotOp (n := n) m a b) (slotProd l w) := by
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hx
  exact slotOp_commute (fun h : m = m' => hm (by rw [h]; exact hm')) _ _ _ _

lemma slotOp_slotProd_comm {m : M} {l : List M} (hm : m ∉ l) (a b : Fin n → ℝ)
    (w : M → Fin n → ℝ) (T : Ten M n) :
    slotOp m a b (slotProd l w T) = slotProd l w (slotOp m a b T) :=
  LinearMap.congr_fun (slotOp_commute_slotProd hm a b w).eq T

lemma slotProd_commute {l l' : List M} (hd : ∀ m ∈ l, m ∉ l') (w w' : M → Fin n → ℝ) :
    Commute (slotProd (n := n) l w) (slotProd l' w') := by
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
  exact slotOp_commute_slotProd (hd m hm) _ _ _

lemma slotProd_comm {l l' : List M} (hd : ∀ m ∈ l, m ∉ l') (w w' : M → Fin n → ℝ)
    (T : Ten M n) : slotProd l w (slotProd l' w' T) = slotProd l' w' (slotProd l w T) :=
  LinearMap.congr_fun (slotProd_commute hd w w').eq T

lemma slotProd_isProj {l : List M} (hl : l.Nodup) {w : M → Fin n → ℝ}
    (hw : ∀ m ∈ l, IsUnitVec (w m)) : IsProj (slotProd l w) := by
  induction l with
  | nil => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | cons m l ih =>
    rw [List.nodup_cons] at hl
    have hP := slotOp_isProj (M := M) m (hw m List.mem_cons_self)
    have hR := ih hl.2 fun m' hm' => hw m' (List.mem_cons_of_mem _ hm')
    constructor
    · intro T
      rw [slotProd_cons, slotProd_cons, ← slotOp_slotProd_comm hl.1, hP.idem, hR.idem]
    · intro T T'
      rw [slotProd_cons, slotProd_cons, hP.symm, hR.symm, slotOp_slotProd_comm hl.1]

/-- `v` with the slots of `l` replaced by `w`. -/
def repl (l : List M) (w v : M → Fin n → ℝ) : M → Fin n → ℝ := fun m => if m ∈ l then w m else v m

omit [Fintype M] in
lemma repl_of_mem {l : List M} (w v : M → Fin n → ℝ) {m : M} (hm : m ∈ l) :
    repl l w v m = w m := if_pos hm

omit [Fintype M] in
lemma repl_of_notMem {l : List M} (w v : M → Fin n → ℝ) {m : M} (hm : m ∉ l) :
    repl l w v m = v m := if_neg hm

omit [Fintype M] in
lemma repl_isUnitVec {l : List M} {w v : M → Fin n → ℝ} (hw : ∀ m ∈ l, IsUnitVec (w m))
    (hv : ∀ m, IsUnitVec (v m)) (m : M) : IsUnitVec (repl l w v m) := by
  by_cases hm : m ∈ l
  · rw [repl_of_mem w v hm]; exact hw m hm
  · rw [repl_of_notMem w v hm]; exact hv m

/-- The action on a pure tensor. -/
lemma slotProd_pureT {l : List M} (hl : l.Nodup) (w v : M → Fin n → ℝ) :
    slotProd l w (pureT v) =
      (l.map fun m => ∑ c, w m c * v m c).prod • pureT (repl l w v) := by
  induction l with
  | nil =>
    have h : repl [] w v = v := by
      funext m
      simp [repl]
    simp [slotProd_nil, h]
  | cons m l ih =>
    rw [List.nodup_cons] at hl
    have h : Function.update (repl l w v) m (w m) = repl (m :: l) w v := by
      funext m'
      by_cases hm' : m' = m
      · subst hm'
        rw [Function.update_self, repl_of_mem w v List.mem_cons_self]
      · rw [Function.update_of_ne hm']
        by_cases hl' : m' ∈ l
        · rw [repl_of_mem w v hl', repl_of_mem w v (List.mem_cons_of_mem _ hl')]
        · rw [repl_of_notMem w v hl', repl_of_notMem w v (by simp [hm', hl'])]
    rw [slotProd_cons, ih hl.2, map_smul, slotOp_pureT, repl_of_notMem w v hl.1, h, smul_smul,
      List.map_cons, List.prod_cons, mul_comm]

/-- A member of the range of `slotProd l w` is fixed by the one-slot projections of `l`. -/
lemma slotOp_slotProd_fix {m : M} {l : List M} (hm : m ∈ l) {w : M → Fin n → ℝ}
    (hw : IsUnitVec (w m)) (T : Ten M n) :
    slotOp m (w m) (w m) (slotProd l w T) = slotProd l w T := by
  induction l with
  | nil => simp at hm
  | cons m' l ih =>
    rw [slotProd_cons]
    by_cases h : m = m'
    · subst h
      exact (slotOp_isProj m hw).idem _
    · have hml : m ∈ l := by
        rcases List.mem_cons.1 hm with h' | h'
        · exact absurd h' h
        · exact h'
      rw [slotOp_comm h, ih hml]

/-- On vectors fixed by the one-slot projections onto `b_m`, `m ∈ h`, the projection onto
`⊗_{m ∈ h} a_m` multiplies the norm by `Π_{m ∈ h} |⟨a_m, b_m⟩|`. -/
lemma norm_slotProd_of_fix {h : List M} (hh : h.Nodup) {a b : M → Fin n → ℝ}
    (ha : ∀ m ∈ h, IsUnitVec (a m)) (hb : ∀ m ∈ h, IsUnitVec (b m)) (Z : Ten M n)
    (hfix : ∀ m ∈ h, slotOp m (b m) (b m) Z = Z) :
    ‖slotProd h a Z‖ = (h.map fun m => |∑ c, a m c * b m c|).prod * ‖Z‖ := by
  induction h with
  | nil => simp [slotProd_nil]
  | cons m h ih =>
    rw [List.nodup_cons] at hh
    have ih' := ih hh.2 (fun m' hm' => ha m' (List.mem_cons_of_mem _ hm'))
      (fun m' hm' => hb m' (List.mem_cons_of_mem _ hm'))
      (fun m' hm' => hfix m' (List.mem_cons_of_mem _ hm'))
    have hfix' : slotOp m (b m) (b m) (slotProd h a Z) = slotProd h a Z := by
      rw [slotOp_slotProd_comm hh.1, hfix m List.mem_cons_self]
    rw [slotProd_cons, ← hfix', norm_slotOp_slotOp m (ha m List.mem_cons_self)
      (hb m List.mem_cons_self), hfix', ih', List.map_cons, List.prod_cons, mul_assoc]

/-- The defect of a pure tensor of unit vectors with respect to one group. -/
lemma norm_sq_defect {g : List M} (hg : g.Nodup) {w v : M → Fin n → ℝ}
    (hw : ∀ m ∈ g, IsUnitVec (w m)) (hv : ∀ m, IsUnitVec (v m)) :
    ‖pureT v - slotProd g w (pureT v)‖ ^ 2 =
      1 - (g.map fun m => ∑ c, w m c * v m c).prod ^ 2 := by
  have h1 := (slotProd_isProj hg hw).norm_sq (pureT v)
  rw [norm_pureT hv] at h1
  have h2 : ‖slotProd g w (pureT v)‖ ^ 2 = (g.map fun m => ∑ c, w m c * v m c).prod ^ 2 := by
    rw [slotProd_pureT hg, norm_smul, norm_pureT (repl_isUnitVec hw hv), mul_one,
      Real.norm_eq_abs, sq_abs]
  linarith

/-- **The double defect.** For two disjoint groups, the complements of the two projections map a
pure tensor of unit vectors to a tensor of squared norm `(1 − θ₁²)(1 − θ₂²)`. -/
lemma norm_sq_double_defect {g₁ g₂ : List M} (h₁ : g₁.Nodup) (h₂ : g₂.Nodup)
    (hd : ∀ m ∈ g₁, m ∉ g₂) {w v : M → Fin n → ℝ} (hw₁ : ∀ m ∈ g₁, IsUnitVec (w m))
    (hw₂ : ∀ m ∈ g₂, IsUnitVec (w m)) (hv : ∀ m, IsUnitVec (v m)) :
    ‖(1 - slotProd g₁ w) ((1 - slotProd g₂ w) (pureT v))‖ ^ 2 =
      (1 - (g₁.map fun m => ∑ c, w m c * v m c).prod ^ 2) *
        (1 - (g₂.map fun m => ∑ c, w m c * v m c).prod ^ 2) := by
  obtain ⟨θ₁, hθ₁⟩ : ∃ θ₁ : ℝ, θ₁ = (g₁.map fun m => ∑ c, w m c * v m c).prod := ⟨_, rfl⟩
  obtain ⟨θ₂, hθ₂⟩ : ∃ θ₂ : ℝ, θ₂ = (g₂.map fun m => ∑ c, w m c * v m c).prod := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Ten M n, Z = pureT v - slotProd g₂ w (pureT v) := ⟨_, rfl⟩
  have hZn : ‖Z‖ ^ 2 = 1 - θ₂ ^ 2 := by rw [hZ, hθ₂]; exact norm_sq_defect h₂ hw₂ hv
  have hθ₂' : (g₂.map fun m => ∑ c, w m c * repl g₁ w v m c).prod = θ₂ := by
    rw [hθ₂]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    rw [repl_of_notMem w v (fun h => hd m h hm)]
  have hRZ : slotProd g₁ w Z =
      θ₁ • (pureT (repl g₁ w v) - slotProd g₂ w (pureT (repl g₁ w v))) := by
    rw [hZ, map_sub, slotProd_comm hd, slotProd_pureT h₁, ← hθ₁, map_smul, smul_sub]
  have hRZn : ‖slotProd g₁ w Z‖ ^ 2 = θ₁ ^ 2 * (1 - θ₂ ^ 2) := by
    rw [hRZ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_sq_defect h₂ hw₂ (repl_isUnitVec hw₁ hv), hθ₂']
  have h3 := (slotProd_isProj h₁ hw₁).norm_sq Z
  have e : (1 - slotProd g₁ w) ((1 - slotProd g₂ w) (pureT v)) = Z - slotProd g₁ w Z := by
    rw [hZ]
    simp [LinearMap.sub_apply]
  rw [e, ← hθ₁, ← hθ₂]
  nlinarith

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Angle ====================

section

/-!
# The angle between two families of tensors, from disjoint groups of slots

The combinatorial core of Lemmas A.1 and A.2 of Zhou, Suzuki, arXiv:2611.05813 (pp. 90–92), for
tensors over an arbitrary finite set of slots. There are two families of points, indexed by `IA`
and `IB`, with unit vectors `a x m` and `b y m` at the slots. Every pair
`((y, ν), (x, ν'))` in `(IB × Fin 2) × (IA × Fin 2)` is given a list of slots `ch (y, ν) (x, ν')`, the
lists being pairwise disjoint; `grp ch (y, ν)` is the union over `(x, ν')`. Suppose

* `Y` is a combination of tensors annihilated by the complements of the projections onto
  `⊗ b y` in the two groups of some `y`,
* `X` is a combination of tensors annihilated, inside every group, by the complements of the
  projections onto `⊗ a x` in the two lists of some `x`,
* `Π_{m ∈ ch g h} |⟨a x m, b y m⟩| ≤ α'` for every pair.

Then `⟨X, Y⟩² ≤ (2 |IB|)(2 |IA|) α'² ‖X‖² ‖Y‖²`.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

variable {M : Type*} [Fintype M] [DecidableEq M] {n : ℕ}
  {IA IB : Type*} [Fintype IA] [DecidableEq IA] [Fintype IB] [DecidableEq IB]

/-- The group of `g`: the union of its lists. -/
noncomputable def grp (ch : IB × Fin 2 → IA × Fin 2 → List M) (g : IB × Fin 2) : List M :=
  (Finset.univ : Finset (IA × Fin 2)).toList.flatMap (ch g)

omit [Fintype M] [DecidableEq M] [DecidableEq IA] [Fintype IB] [DecidableEq IB] in
lemma mem_grp (ch : IB × Fin 2 → IA × Fin 2 → List M) (g : IB × Fin 2) (m : M) :
    m ∈ grp ch g ↔ ∃ h, m ∈ ch g h := by
  simp [grp, List.mem_flatMap]

omit [Fintype M] [DecidableEq M] [DecidableEq IA] [Fintype IB] [DecidableEq IB] in
lemma nodup_grp {ch : IB × Fin 2 → IA × Fin 2 → List M} (hnd : ∀ g h, (ch g h).Nodup)
    (hdisj : ∀ g h g' h', (g, h) ≠ (g', h') → ∀ m ∈ ch g h, m ∉ ch g' h') (g : IB × Fin 2) :
    (grp ch g).Nodup := by
  unfold grp
  rw [List.nodup_flatMap]
  refine ⟨fun h _ => hnd g h, (Finset.nodup_toList _).pairwise_of_forall_ne ?_⟩
  intro h _ h' _ hne m hm hm'
  exact hdisj g h g h' (fun e => hne (Prod.ext_iff.1 e).2) m hm hm'

/-- **The angle estimate for slot groups.** -/
theorem slot_angle (a : IA → M → Fin n → ℝ) (b : IB → M → Fin n → ℝ)
    (ch : IB × Fin 2 → IA × Fin 2 → List M) (hnd : ∀ g h, (ch g h).Nodup)
    (hdisj : ∀ g h g' h', (g, h) ≠ (g', h') → ∀ m ∈ ch g h, m ∉ ch g' h')
    (ha : ∀ g h, ∀ m ∈ ch g h, IsUnitVec (a h.1 m))
    (hb : ∀ g h, ∀ m ∈ ch g h, IsUnitVec (b g.1 m)) {α' : ℝ}
    (hdecay : ∀ g h, ((ch g h).map fun m => |∑ c, a h.1 m c * b g.1 m c|).prod ≤ α')
    (X Y : Ten M n)
    (hY : Y ∈ Submodule.span ℝ {Z : Ten M n | ∃ y : IB,
      (1 - slotProd (grp ch (y, 0)) (b y)) ((1 - slotProd (grp ch (y, 1)) (b y)) Z) = 0})
    (hX : X ∈ Submodule.span ℝ {Z : Ten M n | ∃ x : IA, ∀ g : IB × Fin 2,
      (1 - slotProd (ch g (x, 0)) (a x)) ((1 - slotProd (ch g (x, 1)) (a x)) Z) = 0}) :
    ⟪X, Y⟫ ^ 2 ≤ ((2 * Fintype.card IB : ℕ) : ℝ) * ((2 * Fintype.card IA : ℕ) : ℝ) * α' ^ 2 *
      ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
  have hgn := nodup_grp hnd hdisj
  have hbg : ∀ g : IB × Fin 2, ∀ m ∈ grp ch g, IsUnitVec (b g.1 m) := by
    intro g m hm
    obtain ⟨h, hh⟩ := (mem_grp ch g m).1 hm
    exact hb g h m hh
  -- the two lists of indices
  have hgs : ∀ g : IB × Fin 2, g ∈ (Finset.univ : Finset (IB × Fin 2)).toList :=
    fun g => Finset.mem_toList.2 (Finset.mem_univ g)
  have hhs : ∀ h : IA × Fin 2, h ∈ (Finset.univ : Finset (IA × Fin 2)).toList :=
    fun h => Finset.mem_toList.2 (Finset.mem_univ h)
  refine two_level (Finset.univ : Finset (IB × Fin 2)).toList
    (fun g => slotProd (grp ch g) (b g.1))
    (fun g => (Finset.univ : Finset (IA × Fin 2)).toList.map
      fun h => slotProd (ch g h) (a h.1)) ?_ ?_ ?_ ?_ ?_ X Y ?_ ?_
  · exact fun g _ => slotProd_isProj (hgn g) (hbg g)
  · intro g _ S hS
    obtain ⟨h, _, rfl⟩ := List.mem_map.1 hS
    exact slotProd_isProj (hnd g h) (ha g h)
  · intro g _ S hS W
    obtain ⟨h, _, rfl⟩ := List.mem_map.1 hS
    have hfix : ∀ m ∈ ch g h, slotOp m (b g.1 m) (b g.1 m) (slotProd (grp ch g) (b g.1) W) =
        slotProd (grp ch g) (b g.1) W := fun m hm =>
      slotOp_slotProd_fix ((mem_grp ch g m).2 ⟨h, hm⟩) (hb g h m hm) W
    rw [norm_slotProd_of_fix (hnd g h) (ha g h) (hb g h) _ hfix]
    exact mul_le_mul_of_nonneg_right (hdecay g h) (norm_nonneg _)
  · intro g _
    rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, mul_comm]
  · rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]
  · -- `Y` is annihilated by the complements of the group projections
    have hcomm : ∀ g ∈ (Finset.univ : Finset (IB × Fin 2)).toList,
        ∀ g' ∈ (Finset.univ : Finset (IB × Fin 2)).toList,
        Commute (slotProd (n := n) (grp ch g) (b g.1)) (slotProd (grp ch g') (b g'.1)) := by
      intro g _ g' _
      by_cases hgg : g = g'
      · rw [hgg]
      · refine slotProd_commute ?_ _ _
        intro m hm hm'
        obtain ⟨h, hh⟩ := (mem_grp ch g m).1 hm
        obtain ⟨h', hh'⟩ := (mem_grp ch g' m).1 hm'
        exact hdisj g h g' h' (fun e => hgg (Prod.ext_iff.1 e).1) m hh hh'
    have hle : Submodule.span ℝ {Z : Ten M n | ∃ y : IB,
        (1 - slotProd (grp ch (y, 0)) (b y)) ((1 - slotProd (grp ch (y, 1)) (b y)) Z) = 0} ≤
        LinearMap.ker (killOp ((Finset.univ : Finset (IB × Fin 2)).toList.map
          fun g => slotProd (grp ch g) (b g.1))) := by
      rw [Submodule.span_le]
      rintro Z ⟨y, hZ⟩
      exact killOp_map_eq_zero _ (fun g => slotProd (grp ch g) (b g.1)) hcomm
        (hgs (y, 0)) (hgs (y, 1)) (by simp) Z hZ
    exact hle hY
  · -- `X` is annihilated, in every group, by the complements of the projections of its lists
    intro g _
    have hcomm : ∀ h ∈ (Finset.univ : Finset (IA × Fin 2)).toList,
        ∀ h' ∈ (Finset.univ : Finset (IA × Fin 2)).toList,
        Commute (slotProd (n := n) (ch g h) (a h.1)) (slotProd (ch g h') (a h'.1)) := by
      intro h _ h' _
      by_cases hhh : h = h'
      · rw [hhh]
      · exact slotProd_commute
          (fun m hm hm' => hdisj g h g h' (fun e => hhh (Prod.ext_iff.1 e).2) m hm hm') _ _
    have hle : Submodule.span ℝ {Z : Ten M n | ∃ x : IA, ∀ g : IB × Fin 2,
        (1 - slotProd (ch g (x, 0)) (a x)) ((1 - slotProd (ch g (x, 1)) (a x)) Z) = 0} ≤
        LinearMap.ker (killOp ((Finset.univ : Finset (IA × Fin 2)).toList.map
          fun h => slotProd (ch g h) (a h.1))) := by
      rw [Submodule.span_le]
      rintro Z ⟨x, hZ⟩
      exact killOp_map_eq_zero _ (fun h => slotProd (ch g h) (a h.1)) hcomm
        (hhs (x, 0)) (hhs (x, 1)) (by simp) Z (hZ g)
    exact hle hX

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Levels ====================

section

/-!
# The levels of the slots, and disjoint chunks of slots

Zhou, Suzuki, arXiv:2611.05813, §4.1: the tensor `ψ_j` has `S_j = Σ_{k ≤ h−j} K^k` slots, the first
one carrying the direction of block `j`, the next `K` that of block `j+1`, and so on. With
`sig K k = Σ_{l < k} K^l`, slot `r` has level `k` exactly when `sig K k ≤ r < sig K (k+1)`
(`slotLevel_sig_add`, `slotLevel_le`).

For `j < i`, `p ≥ 4` and `(t s) k' ≤ K`, the tensor `ψ_j^{⊗p}` contains `4 t s` pairwise disjoint
chunks of slots, each with `k' K^{l'}` slots of level `i + l'` for every `l' ≤ h − i`
(`chunkSlot`); this is the room used in the proof of Lemma 5.8 (p. 43), where the tensor contains
`ψ_i^{⊗N}` with `N = p K^{i−j} ≥ 4K`.
-/

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC

/-- `sig K k = Σ_{l < k} K^l`: the first slot of level `k`. -/
def sig (K k : ℕ) : ℕ := ∑ l ∈ Finset.range k, K ^ l

lemma sig_succ (K k : ℕ) : sig K (k + 1) = sig K k + K ^ k := Finset.sum_range_succ _ _

lemma sig_mono (K : ℕ) {k k' : ℕ} (h : k ≤ k') : sig K k ≤ sig K k' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma le_sig {K : ℕ} (hK : 1 ≤ K) (k : ℕ) : k ≤ sig K k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [sig_succ]
    have : 1 ≤ K ^ k := Nat.one_le_pow _ _ hK
    omega

/-- Slot `sig K k + c` with `c < K^k` has level `k`. -/
lemma slotLevel_sig_add {K : ℕ} (hK : 1 ≤ K) (k c : ℕ) (hc : c < K ^ k) :
    slotLevel K (sig K k + c) = k := by
  unfold slotLevel
  have h : (Finset.range (sig K k + c + 1)).filter
      (fun k' => ∑ l ∈ Finset.range (k' + 1), K ^ l ≤ sig K k + c) = Finset.range k := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩
      have h' : sig K (k' + 1) ≤ sig K k + c := h
      by_contra hk
      have h1 : sig K (k + 1) ≤ sig K (k' + 1) := sig_mono K (by omega)
      rw [sig_succ] at h1
      omega
    · intro hk
      refine ⟨?_, ?_⟩
      · have := le_sig hK k
        omega
      · have h1 : sig K (k' + 1) ≤ sig K k := sig_mono K (by omega)
        exact h1.trans (Nat.le_add_right _ _)
  rw [h, Finset.card_range]

/-- A slot before `sig K (k+1)` has level at most `k`. -/
lemma slotLevel_le {K : ℕ} (k r : ℕ) (hr : r < sig K (k + 1)) : slotLevel K r ≤ k := by
  unfold slotLevel
  have h : (Finset.range (r + 1)).filter (fun k' => ∑ l ∈ Finset.range (k' + 1), K ^ l ≤ r) ⊆
      Finset.range k := by
    intro k' hk'
    rw [Finset.mem_filter] at hk'
    have h' : sig K (k' + 1) ≤ r := hk'.2
    rw [Finset.mem_range]
    by_contra hk
    have h1 : sig K (k + 1) ≤ sig K (k' + 1) := sig_mono K (by omega)
    omega
  calc _ ≤ (Finset.range k).card := Finset.card_le_card h
    _ = k := Finset.card_range k

lemma S_eq_sig (n : ℕ) (j : Lvl n) : S n j = sig (KK n) (hh n - j + 1) := rfl

lemma one_le_KK (n : ℕ) : 1 ≤ KK n := by
  unfold KK QQ
  exact Nat.one_le_pow _ _ (Nat.one_le_two_pow)

lemma S_pos (n : ℕ) (j : Lvl n) : 0 < S n j := by
  rw [S_eq_sig]
  have := le_sig (one_le_KK n) (hh n - j + 1)
  omega

lemma four_le_deg {n : ℕ} (p : Deg n) : 4 ≤ p.1 := by
  have h := p.2
  unfold degs at h
  rw [Finset.mem_filter] at h
  exact h.2.1

/-- The level of a slot of `ψ_j^{⊗p}`. -/
noncomputable def lvl {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : ℕ :=
  (j : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j)

lemma lvl_le {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : lvl j p m ≤ hh n := by
  unfold lvl
  have h1 : (m : ℕ) % S n j < sig (KK n) (hh n - j + 1) := by
    rw [← S_eq_sig]
    exact Nat.mod_lt _ (S_pos n j)
  have h2 := slotLevel_le (hh n - j) _ h1
  have h3 : (j : ℕ) ≤ hh n := Nat.lt_succ_iff.1 j.2
  omega

lemma le_lvl {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : (j : ℕ) ≤ lvl j p m :=
  Nat.le_add_right _ _

/-! ## Chunks -/

section Chunks

variable {n : ℕ} {i j : Lvl n} (hji : j < i) (p : Deg n) {ts k' : ℕ} (hk : ts * k' ≤ KK n)

/-- The index set of one chunk: for each `l' ≤ h − i`, `k' K^{l'}` positions. -/
abbrev ChunkIdx (n : ℕ) (i : Lvl n) (k' : ℕ) := Σ l' : Fin (hh n - i + 1), Fin (k' * KK n ^ (l' : ℕ))

/-- The position inside one copy of `ψ_j` of an element of chunk `q`. -/
noncomputable def chunkPos (n : ℕ) (i j : Lvl n) {k' : ℕ} (q : ℕ) (z : ChunkIdx n i k') : ℕ :=
  sig (KK n) ((i : ℕ) - j + z.1) + (q * (k' * KK n ^ (z.1 : ℕ)) + z.2)

include hji hk in
lemma chunkPos_lt_pow {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') :
    q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < KK n ^ ((i : ℕ) - j + z.1) := by
  have hK := one_le_KK n
  have hji' : (j : ℕ) < i := hji
  have h1 : (z.2 : ℕ) < k' * KK n ^ (z.1 : ℕ) := z.2.2
  have h2 : q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < ts * (k' * KK n ^ (z.1 : ℕ)) := by
    calc q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < q * (k' * KK n ^ (z.1 : ℕ)) + k' * KK n ^ (z.1 : ℕ) :=
          Nat.add_lt_add_left h1 _
      _ = (q + 1) * (k' * KK n ^ (z.1 : ℕ)) := by ring
      _ ≤ ts * (k' * KK n ^ (z.1 : ℕ)) := Nat.mul_le_mul_right _ hq
  have h3 : ts * (k' * KK n ^ (z.1 : ℕ)) ≤ KK n ^ ((i : ℕ) - j + z.1) := by
    calc ts * (k' * KK n ^ (z.1 : ℕ)) = ts * k' * KK n ^ (z.1 : ℕ) := by ring
      _ ≤ KK n * KK n ^ (z.1 : ℕ) := Nat.mul_le_mul_right _ hk
      _ ≤ KK n ^ ((i : ℕ) - j) * KK n ^ (z.1 : ℕ) :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      _ = KK n ^ ((i : ℕ) - j + z.1) := (pow_add _ _ _).symm
  omega

include hji hk in
lemma chunkPos_lt {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') : chunkPos n i j q z < S n j := by
  have h1 := chunkPos_lt_pow hji hk hq z
  have h2 : sig (KK n) ((i : ℕ) - j + z.1 + 1) ≤ sig (KK n) (hh n - j + 1) := by
    refine sig_mono _ ?_
    have h3 : (z.1 : ℕ) < hh n - i + 1 := z.1.2
    have h4 : (j : ℕ) < i := hji
    have h5 : (i : ℕ) ≤ hh n := Nat.lt_succ_iff.1 i.2
    omega
  rw [sig_succ] at h2
  rw [S_eq_sig]
  unfold chunkPos
  omega

include hji hk in
lemma slotLevel_chunkPos {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') :
    slotLevel (KK n) (chunkPos n i j q z) = (i : ℕ) - j + z.1 :=
  slotLevel_sig_add (one_le_KK n) _ _ (chunkPos_lt_pow hji hk hq z)

/-- The slot of `ψ_j^{⊗p}` in copy `e < 4`, chunk `q`, at the index `z`. -/
noncomputable def chunkSlot (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') : Fin (p.1 * S n j) :=
  ⟨(e : ℕ) * S n j + chunkPos n i j q z, by
    have h1 := chunkPos_lt hji hk q.2 z
    have h2 : ((e : ℕ) + 1) * S n j ≤ p.1 * S n j :=
      Nat.mul_le_mul_right _ (by have := e.2; have := four_le_deg p; omega)
    have h3 : ((e : ℕ) + 1) * S n j = (e : ℕ) * S n j + S n j := by ring
    omega⟩

lemma chunkSlot_mod (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    ((chunkSlot hji p hk e q z : Fin (p.1 * S n j)) : ℕ) % S n j = chunkPos n i j q z := by
  show ((e : ℕ) * S n j + chunkPos n i j q z) % S n j = _
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (chunkPos_lt hji hk q.2 z)]

lemma chunkSlot_div (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    ((chunkSlot hji p hk e q z : Fin (p.1 * S n j)) : ℕ) / S n j = e := by
  show ((e : ℕ) * S n j + chunkPos n i j q z) / S n j = _
  have h1 := chunkPos_lt hji hk q.2 z
  refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
  have h3 : ((e : ℕ) + 1) * S n j = (e : ℕ) * S n j + S n j := by ring
  omega

/-- The level of a chunk slot. -/
lemma lvl_chunkSlot (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    lvl j p (chunkSlot hji p hk e q z) = (i : ℕ) + z.1 := by
  unfold lvl
  rw [chunkSlot_mod, slotLevel_chunkPos hji hk q.2 z]
  have h4 : (j : ℕ) < i := hji
  omega

/-- Different copies, chunks or indices give different slots. -/
lemma chunkSlot_injective {e e' : Fin (2 * 2)} {q q' : Fin ts} {z z' : ChunkIdx n i k'}
    (h : chunkSlot hji p hk e q z = chunkSlot hji p hk e' q' z') : e = e' ∧ q = q' ∧ z = z' := by
  have hd : (e : ℕ) = e' := by rw [← chunkSlot_div hji p hk e q z, h, chunkSlot_div]
  have hm : chunkPos n i j q z = chunkPos n i j q' z' := by
    rw [← chunkSlot_mod hji p hk e q z, h, chunkSlot_mod]
  have hl : (z.1 : ℕ) = z'.1 := by
    have h1 := slotLevel_chunkPos hji hk q.2 z
    have h2 := slotLevel_chunkPos hji hk q'.2 z'
    rw [hm] at h1
    omega
  obtain ⟨l', c⟩ := z
  obtain ⟨l'', c'⟩ := z'
  have hl' : l' = l'' := Fin.ext hl
  subst hl'
  unfold chunkPos at hm
  have hw : 0 < k' * KK n ^ (l' : ℕ) := lt_of_le_of_lt (Nat.zero_le _) c.2
  have hqc : q.1 * (k' * KK n ^ (l' : ℕ)) + c = q'.1 * (k' * KK n ^ (l' : ℕ)) + c' := by
    simpa using hm
  have hq1 : (q.1 * (k' * KK n ^ (l' : ℕ)) + c) / (k' * KK n ^ (l' : ℕ)) = q.1 := by
    refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
    have := c.2
    have h3 : (q.1 + 1) * (k' * KK n ^ (l' : ℕ)) =
        q.1 * (k' * KK n ^ (l' : ℕ)) + k' * KK n ^ (l' : ℕ) := by ring
    omega
  have hq2 : (q'.1 * (k' * KK n ^ (l' : ℕ)) + c') / (k' * KK n ^ (l' : ℕ)) = q'.1 := by
    refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
    have := c'.2
    have h3 : (q'.1 + 1) * (k' * KK n ^ (l' : ℕ)) =
        q'.1 * (k' * KK n ^ (l' : ℕ)) + k' * KK n ^ (l' : ℕ) := by ring
    omega
  have hqq : q.1 = q'.1 := by rw [← hq1, hqc, hq2]
  have hcc : (c : ℕ) = c' := by
    rw [hqq] at hqc
    omega
  exact ⟨Fin.ext hd, Fin.ext hqq, by rw [Fin.ext hcc]⟩

end Chunks

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Cutoff ====================

section

/-!
# The radial cutoff vanishes to second order at its zeros

Zhou, Suzuki, arXiv:2611.05813, footnote 2 (p. 24): `χ = 1` on `[0.7, 0.95]`, with support
`[0.65, 1]`. In the proof of Lemma 5.8 (p. 43) the source uses that the cutoff `C_j` is smooth and
nonnegative, so that its gradient vanishes at its zeros. Here the same conclusion is drawn from an
explicit bound: `χ(r) ≤ C (r − r₀)²` whenever `χ(r₀) = 0` (`chiCut_le_sq_of_zero`), which follows
from `e^{−1/t} ≤ 2t²`. No derivative of `χ` is needed.
-/

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC

lemma bumpRho_nonneg (t : ℝ) : 0 ≤ bumpRho t := by
  unfold bumpRho
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma bumpRho_of_nonpos {t : ℝ} (h : t ≤ 0) : bumpRho t = 0 := by
  unfold bumpRho
  rw [if_neg (not_lt.2 h)]

lemma bumpRho_pos {t : ℝ} (h : 0 < t) : 0 < bumpRho t := by
  unfold bumpRho
  rw [if_pos h]
  exact Real.exp_pos _

lemma bumpRho_le_sq {t : ℝ} (h : 0 < t) : bumpRho t ≤ 2 * t ^ 2 := by
  unfold bumpRho
  rw [if_pos h]
  have hx : 0 < 1 / t := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hx.le
  have h2 : (1 / t) ^ 2 / 2 ≤ Real.exp (1 / t) := by nlinarith [sq_nonneg (1 / t)]
  have h3 : Real.exp (-1 / t) = (Real.exp (1 / t))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [h3, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  calc (2 * t ^ 2)⁻¹ = (1 / t) ^ 2 / 2 := by
        field_simp
    _ ≤ _ := h2

/-- One factor of `χ`: `G(a) = ϱ(a) / (ϱ(a) + ϱ(1/20 − a))`. -/
noncomputable def Gcut (a : ℝ) : ℝ := bumpRho a / (bumpRho a + bumpRho (1 / 20 - a))

/-- The constant of the quadratic bound. -/
noncomputable def Cg : ℝ := 2 * Real.exp 40

lemma Cg_pos : 0 < Cg := by
  unfold Cg
  positivity

lemma Gcut_nonneg (a : ℝ) : 0 ≤ Gcut a :=
  div_nonneg (bumpRho_nonneg a) (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg _))

lemma Gcut_le_one (a : ℝ) : Gcut a ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (bumpRho_nonneg _))
    (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg _))

lemma Gcut_of_nonpos {a : ℝ} (h : a ≤ 0) : Gcut a = 0 := by
  unfold Gcut
  rw [bumpRho_of_nonpos h, zero_div]

lemma Gcut_pos {a : ℝ} (h : 0 < a) : 0 < Gcut a :=
  div_pos (bumpRho_pos h) (add_pos_of_pos_of_nonneg (bumpRho_pos h) (bumpRho_nonneg _))

lemma Gcut_le_sq {a : ℝ} (h : 0 ≤ a) : Gcut a ≤ Cg * a ^ 2 := by
  have he : (800 : ℝ) ≤ Real.exp 40 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 40)
    norm_num at this
    linarith
  rcases eq_or_lt_of_le h with h0 | hpos
  · rw [← h0, Gcut_of_nonpos le_rfl]
    simp
  by_cases hbig : (1 : ℝ) / 40 ≤ a
  · have h1 : (1 : ℝ) / 1600 ≤ a ^ 2 := by nlinarith
    have h2 : 1 ≤ Cg * a ^ 2 := by
      unfold Cg
      nlinarith [Real.exp_pos 40]
    exact (Gcut_le_one a).trans h2
  · have hb : (1 : ℝ) / 40 < 1 / 20 - a := by
      have := not_le.1 hbig
      linarith
    have hb0 : 0 < 1 / 20 - a := by linarith
    have hρb : Real.exp (-40) ≤ bumpRho (1 / 20 - a) := by
      unfold bumpRho
      rw [if_pos hb0]
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hb0]
      linarith
    have hden : 0 < bumpRho a + bumpRho (1 / 20 - a) :=
      add_pos_of_pos_of_nonneg (bumpRho_pos hpos) (bumpRho_nonneg _)
    unfold Gcut
    rw [div_le_iff₀ hden]
    have h1 := bumpRho_le_sq hpos
    have h2 : 1 ≤ Real.exp 40 * bumpRho (1 / 20 - a) := by
      have h3 : Real.exp 40 * Real.exp (-40) = 1 := by rw [← Real.exp_add]; simp
      calc (1 : ℝ) = Real.exp 40 * Real.exp (-40) := h3.symm
        _ ≤ Real.exp 40 * bumpRho (1 / 20 - a) :=
            mul_le_mul_of_nonneg_left hρb (Real.exp_pos _).le
    have h4 : 0 ≤ a ^ 2 := sq_nonneg a
    have h5 : 0 ≤ Cg * a ^ 2 * bumpRho a :=
      mul_nonneg (mul_nonneg Cg_pos.le h4) (bumpRho_nonneg a)
    calc bumpRho a ≤ 2 * a ^ 2 := h1
      _ ≤ 2 * a ^ 2 * (Real.exp 40 * bumpRho (1 / 20 - a)) := le_mul_of_one_le_right (by positivity) h2
      _ = Cg * a ^ 2 * bumpRho (1 / 20 - a) := by unfold Cg; ring
      _ ≤ Cg * a ^ 2 * (bumpRho a + bumpRho (1 / 20 - a)) := by nlinarith

lemma chiCut_eq (r : ℝ) : chiCut r = Gcut (r - 0.65) * Gcut (1 - r) := by
  have e1 : (0.7 : ℝ) - r = 1 / 20 - (r - 0.65) := by norm_num; ring
  have e2 : r - (0.95 : ℝ) = 1 / 20 - (1 - r) := by norm_num; ring
  unfold chiCut Gcut
  rw [e1, e2]

lemma chiCut_nonneg (r : ℝ) : 0 ≤ chiCut r := by
  rw [chiCut_eq]
  exact mul_nonneg (Gcut_nonneg _) (Gcut_nonneg _)

lemma chiCut_le_one (r : ℝ) : chiCut r ≤ 1 := by
  rw [chiCut_eq]
  exact mul_le_one₀ (Gcut_le_one _) (Gcut_nonneg _) (Gcut_le_one _)

lemma chiCut_of_le {r : ℝ} (h : r ≤ 0.65) : chiCut r = 0 := by
  rw [chiCut_eq, Gcut_of_nonpos (by linarith), zero_mul]

/-- `χ(r) ≤ C (r − r₀)²` at a zero `r₀` of `χ`. -/
lemma chiCut_le_sq_of_zero {r₀ r : ℝ} (h0 : chiCut r₀ = 0) : chiCut r ≤ Cg * (r - r₀) ^ 2 := by
  rw [chiCut_eq] at h0
  have hCg := Cg_pos
  rcases mul_eq_zero.1 h0 with h | h
  · have hr0 : r₀ ≤ 0.65 := by
      by_contra hc
      exact (Gcut_pos (by linarith : (0 : ℝ) < r₀ - 0.65)).ne' h
    have h1 : chiCut r ≤ Gcut (r - 0.65) := by
      rw [chiCut_eq]
      exact mul_le_of_le_one_right (Gcut_nonneg _) (Gcut_le_one _)
    by_cases hr : r - 0.65 ≤ 0
    · rw [Gcut_of_nonpos hr] at h1
      exact h1.trans (by positivity)
    · have hr' : 0 ≤ r - 0.65 := (not_le.1 hr).le
      have h2 : (r - 0.65) ^ 2 ≤ (r - r₀) ^ 2 := pow_le_pow_left₀ hr' (by linarith) 2
      exact h1.trans ((Gcut_le_sq hr').trans (mul_le_mul_of_nonneg_left h2 hCg.le))
  · have hr0 : 1 ≤ r₀ := by
      by_contra hc
      exact (Gcut_pos (by linarith : (0 : ℝ) < 1 - r₀)).ne' h
    have h1 : chiCut r ≤ Gcut (1 - r) := by
      rw [chiCut_eq]
      exact mul_le_of_le_one_left (Gcut_nonneg _) (Gcut_le_one _)
    by_cases hr : 1 - r ≤ 0
    · rw [Gcut_of_nonpos hr] at h1
      exact h1.trans (by positivity)
    · have hr' : 0 ≤ 1 - r := (not_le.1 hr).le
      have h2 : (1 - r) ^ 2 ≤ (r - r₀) ^ 2 := by
        have h3 : (1 - r) ^ 2 ≤ (r₀ - r) ^ 2 := pow_le_pow_left₀ hr' (by linarith) 2
        have h4 : (r₀ - r) ^ 2 = (r - r₀) ^ 2 := by ring
        rw [← h4]
        exact h3
      exact h1.trans ((Gcut_le_sq hr').trans (mul_le_mul_of_nonneg_left h2 hCg.le))

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Feat ====================

section

/-!
# The features as pure tensors

Zhou, Suzuki, arXiv:2611.05813, §4.1 (15)–(16): the feature `Φ_{j,p}(x) = √n a_{j,p} C_j(x)
ψ_j(x)^{⊗p}` lives in block `(j, p)` of the coefficient space, where it is a multiple of the pure
tensor whose slot `m` carries the direction of the block of `x` at the level of `m`
(`blockProj_feat_self`).

* `quad_vanish`: if `‖Λ (T y')‖ ≤ C ‖y' − y‖²` near `y` for a continuous linear `Λ`, then `Λ`
  annihilates `T y` and every `D_v T (y)` (the derivative being `0` by convention when `T` is not
  differentiable at `y`). This replaces explicit formulas for the derivatives of the features.
* `feat_zero_of_Ccut`: at a zero of the cutoff, the feature and its derivatives vanish
  (first step of the proof of Lemma 5.8, p. 43).
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

/-! ## Sums in Euclidean spaces -/

lemma inner_eq_sum {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ k, x k * y k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

lemma norm_sq_eq_sum {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ k, x k * x k := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]

lemma inner_eq_of_unit {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {u v : F}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫ = 1 - ‖v - u‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real v u
  rw [hu, hv, real_inner_comm] at h
  linarith

lemma norm_normalize_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : F}
    (hu : u ≠ 0) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v - ‖u‖⁻¹ • u‖ ≤ 2 * ‖v - u‖ / ‖u‖ := by
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have e : ‖v‖⁻¹ • v - ‖u‖⁻¹ • u = ‖u‖⁻¹ • (v - u) + (‖v‖⁻¹ - ‖u‖⁻¹) • v := by
    rw [smul_sub, sub_smul]
    abel
  have h1 : ‖(‖v‖⁻¹ - ‖u‖⁻¹) • v‖ ≤ ‖v - u‖ / ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have e2 : ‖v‖⁻¹ - ‖u‖⁻¹ = (‖u‖ - ‖v‖) / (‖v‖ * ‖u‖) := inv_sub_inv hvn.ne' hun.ne'
    have h3 : |‖u‖ - ‖v‖| ≤ ‖v - u‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le v u
    rw [e2, abs_div, abs_of_pos (mul_pos hvn hun), div_mul_eq_mul_div,
      div_le_div_iff₀ (mul_pos hvn hun) hun]
    nlinarith [mul_le_mul_of_nonneg_right h3 (mul_pos hvn hun).le]
  have h2 : ‖‖u‖⁻¹ • (v - u)‖ = ‖v - u‖ / ‖u‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  rw [e]
  calc ‖‖u‖⁻¹ • (v - u) + (‖v‖⁻¹ - ‖u‖⁻¹) • v‖
      ≤ ‖‖u‖⁻¹ • (v - u)‖ + ‖(‖v‖⁻¹ - ‖u‖⁻¹) • v‖ := norm_add_le _ _
    _ ≤ ‖v - u‖ / ‖u‖ + ‖v - u‖ / ‖u‖ := by rw [h2]; linarith
    _ = 2 * ‖v - u‖ / ‖u‖ := by ring

variable {n : ℕ}

/-! ## Blocks and directions -/

lemma blk_apply (x : Point (dn n)) (l : Lvl n) (a : Fin n) :
    blk x l a = x (finProdFinEquiv (l, a)) := rfl

lemma blk_sub (x y : Point (dn n)) (l : Lvl n) : blk (x - y) l = blk x l - blk y l := by
  ext a
  show (x - y) (finProdFinEquiv (l, a)) = x (finProdFinEquiv (l, a)) - y (finProdFinEquiv (l, a))
  rfl

lemma norm_blk_le (x : Point (dn n)) (l : Lvl n) : ‖blk x l‖ ≤ ‖x‖ := by
  have h : ‖blk x l‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    have h1 : ∑ k : Fin (dn n), x k * x k =
        ∑ q : Lvl n × Fin n, x (finProdFinEquiv q) * x (finProdFinEquiv q) :=
      (Equiv.sum_comp finProdFinEquiv (fun k : Fin ((hh n + 1) * n) => x k * x k)).symm
    rw [h1, Fintype.sum_prod_type]
    exact Finset.single_le_sum
      (f := fun l' : Lvl n => ∑ a, x (finProdFinEquiv (l', a)) * x (finProdFinEquiv (l', a)))
      (fun l' _ => Finset.sum_nonneg fun a _ => mul_self_nonneg _) (Finset.mem_univ l)
  exact le_of_sq_le_sq h (norm_nonneg _)

lemma norm_blk_sub_le (x y : Point (dn n)) (l : Lvl n) : ‖blk y l - blk x l‖ ≤ ‖y - x‖ := by
  rw [← blk_sub]
  exact norm_blk_le _ _

lemma norm_dir {x : Point (dn n)} {l : Lvl n} (h : blk x l ≠ 0) : ‖dir x l‖ = 1 := by
  unfold dir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma norm_dir_le (x : Point (dn n)) (l : Lvl n) : ‖dir x l‖ ≤ 1 := by
  by_cases h : blk x l = 0
  · unfold dir
    rw [h, smul_zero, norm_zero]
    exact zero_le_one
  · exact (norm_dir h).le

lemma norm_dir_sub_le {x y : Point (dn n)} {l : Lvl n} (hx : blk x l ≠ 0) (hy : blk y l ≠ 0) :
    ‖dir y l - dir x l‖ ≤ 2 * ‖y - x‖ / ‖blk x l‖ :=
  (norm_normalize_sub_le hx hy).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_blk_sub_le x y l) zero_le_two) (norm_nonneg _))

/-- The direction of level `l`, as a function of the coordinate. -/
noncomputable def uvec (x : Point (dn n)) (l : ℕ) : Fin n → ℝ := fun c => extendDirs (dir x) l c

lemma uvec_of_lt (x : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) (c : Fin n) :
    uvec x l c = dir x ⟨l, hl⟩ c := by
  unfold uvec extendDirs
  rw [dif_pos hl]

lemma sum_uvec_mul (x y : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) :
    ∑ c, uvec x l c * uvec y l c = ⟪dir x ⟨l, hl⟩, dir y ⟨l, hl⟩⟫ := by
  rw [inner_eq_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [uvec_of_lt x hl, uvec_of_lt y hl]

lemma uvec_isUnitVec (x : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) (hx : blk x ⟨l, hl⟩ ≠ 0) :
    IsUnitVec (uvec x l) := by
  unfold IsUnitVec
  rw [sum_uvec_mul x x hl, real_inner_self_eq_norm_sq, norm_dir hx, one_pow]

lemma sum_uvec_sq_le (x : Point (dn n)) (l : ℕ) : ∑ c, uvec x l c * uvec x l c ≤ 1 := by
  by_cases hl : l < hh n + 1
  · rw [sum_uvec_mul x x hl, real_inner_self_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (norm_dir_le _ _)
  · have h : ∀ c, uvec x l c = 0 := fun c => by
      unfold uvec extendDirs
      rw [dif_neg hl]
      rfl
    simp [h]

/-! ## The blocks of the coefficient space -/

/-- The component of a coefficient vector in block `(j, p)`. -/
noncomputable def blockProj (j : Lvl n) (p : Deg n) :
    Coef n →ₗ[ℝ] Ten (Fin (p.1 * S n j)) n where
  toFun X := WithLp.toLp 2 fun ι => X ⟨(j, p), ι⟩
  map_add' X Y := by
    ext ι
    simp
  map_smul' r X := by
    ext ι
    simp

lemma blockProj_apply (j : Lvl n) (p : Deg n) (X : Coef n) (ι : Fin (p.1 * S n j) → Fin n) :
    blockProj j p X ι = X ⟨(j, p), ι⟩ := rfl

/-- The directions carried by the slots of block `(j, p)` at the point `x`. -/
noncomputable def vfield (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    Fin (p.1 * S n j) → Fin n → ℝ := fun m => uvec x (lvl j p m)

/-- In its own block the feature is a multiple of a pure tensor. -/
lemma blockProj_feat_self (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    blockProj j p (feat j p x) =
      (Real.sqrt n * aa n j p * Ccut j x) • pureT (vfield j p x) := by
  ext ι
  rw [blockProj_apply, PiLp.smul_apply, smul_eq_mul, pureT_apply]
  simp [feat, tensorPow, vfield, uvec, lvl]

lemma blockProj_feat_ne {j j' : Lvl n} {p p' : Deg n} (h : (j', p') ≠ (j, p))
    (x : Point (dn n)) : blockProj j' p' (feat j p x) = 0 := by
  ext ι
  rw [blockProj_apply]
  simp [feat, h]

lemma inner_eq_sum_blocks (X Y : Coef n) :
    ⟪X, Y⟫ = ∑ b : Lvl n × Deg n, ⟪blockProj b.1 b.2 X, blockProj b.1 b.2 Y⟫ := by
  rw [inner_eq_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_ten]
  rfl

lemma norm_sq_eq_sum_blocks (X : Coef n) :
    ‖X‖ ^ 2 = ∑ b : Lvl n × Deg n, ‖blockProj b.1 b.2 X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_blocks]
  exact Finset.sum_congr rfl fun b _ => real_inner_self_eq_norm_sq _

lemma norm_pureT_le_one {M : Type*} [Fintype M] [DecidableEq M] {v : M → Fin n → ℝ}
    (hv : ∀ m, ∑ c, v m c * v m c ≤ 1) : ‖pureT v‖ ≤ 1 := by
  have h : ‖pureT v‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_pureT]
    exact Finset.prod_le_one (fun m _ => Finset.sum_nonneg fun c _ => mul_self_nonneg _)
      (fun m _ => hv m)
  have h0 := norm_nonneg (pureT v)
  nlinarith

lemma norm_feat_le (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    ‖feat j p x‖ ≤ Real.sqrt n * |aa n j p| * |Ccut j x| := by
  have h1 : ‖feat j p x‖ ^ 2 = ‖blockProj j p (feat j p x)‖ ^ 2 := by
    rw [norm_sq_eq_sum_blocks]
    refine Finset.sum_eq_single (j, p) (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)
    rw [blockProj_feat_ne (j' := b.1) (p' := b.2) hb, norm_zero]
    simp
  have h2 : ‖blockProj j p (feat j p x)‖ ≤ Real.sqrt n * |aa n j p| * |Ccut j x| := by
    rw [blockProj_feat_self, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (by positivity)
      (norm_pureT_le_one fun m => sum_uvec_sq_le x _)
  have h3 : ‖feat j p x‖ ^ 2 ≤ (Real.sqrt n * |aa n j p| * |Ccut j x|) ^ 2 := by
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  exact le_of_sq_le_sq h3 (by positivity)

/-! ## The cutoff `C_j` -/

lemma Ccut_nonneg (j : Lvl n) (x : Point (dn n)) : 0 ≤ Ccut j x :=
  Finset.prod_nonneg fun _ _ => chiCut_nonneg _

lemma Ccut_le_factor (j : Lvl n) (x : Point (dn n)) {l : Lvl n} (hl : j ≤ l) :
    Ccut j x ≤ chiCut (‖blk x l‖ / Real.sqrt n) := by
  unfold Ccut
  have hm : l ∈ Finset.univ.filter (fun l' : Lvl n => j ≤ l') := by simp [hl]
  rw [← Finset.mul_prod_erase _ _ hm]
  exact mul_le_of_le_one_right (chiCut_nonneg _)
    (Finset.prod_le_one (fun _ _ => chiCut_nonneg _) (fun _ _ => chiCut_le_one _))

lemma factor_ne_zero_of_Ccut_ne {j : Lvl n} {x : Point (dn n)} (h : Ccut j x ≠ 0) {l : Lvl n}
    (hl : j ≤ l) : chiCut (‖blk x l‖ / Real.sqrt n) ≠ 0 := by
  intro h0
  apply h
  unfold Ccut
  exact Finset.prod_eq_zero
    (by simp [hl] : l ∈ Finset.univ.filter (fun l' : Lvl n => j ≤ l')) h0

lemma blk_ne_zero_of_Ccut_ne {j : Lvl n} {x : Point (dn n)} (h : Ccut j x ≠ 0) {l : Lvl n}
    (hl : j ≤ l) : blk x l ≠ 0 := by
  intro h0
  apply factor_ne_zero_of_Ccut_ne h hl
  rw [h0, norm_zero, zero_div]
  exact chiCut_of_le (by norm_num)

lemma Ccut_ne_of_le {i j : Lvl n} (hji : j ≤ i) {x : Point (dn n)} (h : Ccut j x ≠ 0) :
    Ccut i x ≠ 0 := by
  unfold Ccut
  rw [Finset.prod_ne_zero_iff]
  intro l hl
  exact factor_ne_zero_of_Ccut_ne h (hji.trans (Finset.mem_filter.1 hl).2)

/-! ## Vanishing to second order -/

/-- If `Λ ∘ T` is of second order at `y`, then `Λ` annihilates `T y` and the derivatives of `T`
at `y`. -/
lemma quad_vanish {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E → F) (Λ : F →L[ℝ] G) (y : E) (C : ℝ)
    (h : ∀ᶠ y' in nhds y, ‖Λ (T y')‖ ≤ C * ‖y' - y‖ ^ 2) :
    Λ (T y) = 0 ∧ ∀ v, Λ (fderiv ℝ T y v) = 0 := by
  have h0 : Λ (T y) = 0 := by
    have h1 := h.self_of_nhds
    simpa using h1
  refine ⟨h0, fun v => ?_⟩
  by_cases hd : DifferentiableAt ℝ T y
  · have h1 : HasFDerivAt (⇑Λ ∘ T) (Λ.comp (fderiv ℝ T y)) y :=
      Λ.hasFDerivAt.comp y hd.hasFDerivAt
    have h2 : HasFDerivAt (⇑Λ ∘ T) (0 : E →L[ℝ] G) y := by
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      have hball : ∀ᶠ y' in nhds y, ‖y' - y‖ < ε / (|C| + 1) := by
        have hmem : Metric.ball y (ε / (|C| + 1)) ∈ nhds y :=
          Metric.ball_mem_nhds y (by positivity)
        filter_upwards [hmem] with y' hy'
        rwa [Metric.mem_ball, dist_eq_norm] at hy'
      filter_upwards [h, hball] with y' hy' hb
      show ‖Λ (T y') - Λ (T y) - 0‖ ≤ ε * ‖y' - y‖
      rw [h0, sub_zero, sub_zero]
      have e : (|C| + 1) * (ε / (|C| + 1)) = ε := by
        field_simp
      have h3 : |C| * ‖y' - y‖ ≤ ε := by
        calc |C| * ‖y' - y‖ ≤ (|C| + 1) * (ε / (|C| + 1)) :=
              mul_le_mul (by linarith) hb.le (norm_nonneg _) (by positivity)
          _ = ε := e
      calc ‖Λ (T y')‖ ≤ C * ‖y' - y‖ ^ 2 := hy'
        _ ≤ |C| * ‖y' - y‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
        _ = |C| * ‖y' - y‖ * ‖y' - y‖ := by ring
        _ ≤ ε * ‖y' - y‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    have h3 := h1.unique h2
    have h4 := congrArg (fun L : E →L[ℝ] G => L v) h3
    simpa using h4
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

/-- At a zero of the cutoff `C_j` the feature `Φ_{j,p}` and its derivatives vanish. -/
lemma feat_zero_of_Ccut (j : Lvl n) (p : Deg n) {y : Point (dn n)} (hy : Ccut j y = 0) :
    feat j p y = 0 ∧ ∀ v, fderiv ℝ (feat j p) y v = 0 := by
  have hq := quad_vanish (feat j p) (ContinuousLinearMap.id ℝ (Coef n)) y
    (Real.sqrt n * |aa n j p| * (Cg / n)) (Filter.Eventually.of_forall fun y' => ?_)
  · simpa using hq
  rw [ContinuousLinearMap.id_apply]
  have h1 := norm_feat_le j p y'
  by_cases hn : n = 0
  · subst hn
    simp only [CharP.cast_eq_zero, Real.sqrt_zero, zero_mul] at h1 ⊢
    exact h1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold Ccut at hy
  obtain ⟨l, hl, hl0⟩ := Finset.prod_eq_zero_iff.1 hy
  have hjl : j ≤ l := (Finset.mem_filter.1 hl).2
  have h2 : Ccut j y' ≤ Cg / n * ‖y' - y‖ ^ 2 := by
    have h3 := (Ccut_le_factor j y' hjl).trans (chiCut_le_sq_of_zero hl0)
    have h4 : (‖blk y' l‖ / Real.sqrt n - ‖blk y l‖ / Real.sqrt n) ^ 2 ≤ ‖y' - y‖ ^ 2 / n := by
      rw [← sub_div, div_pow, Real.sq_sqrt hnpos.le]
      refine div_le_div_of_nonneg_right ?_ hnpos.le
      have h5 : |‖blk y' l‖ - ‖blk y l‖| ≤ ‖y' - y‖ :=
        (abs_norm_sub_norm_le _ _).trans (norm_blk_sub_le y y' l)
      have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
      rwa [sq_abs] at h6
    calc Ccut j y' ≤ Cg * (‖blk y' l‖ / Real.sqrt n - ‖blk y l‖ / Real.sqrt n) ^ 2 := h3
      _ ≤ Cg * (‖y' - y‖ ^ 2 / n) := mul_le_mul_of_nonneg_left h4 Cg_pos.le
      _ = Cg / n * ‖y' - y‖ ^ 2 := by ring
  rw [abs_of_nonneg (Ccut_nonneg j y')] at h1
  calc ‖feat j p y'‖ ≤ Real.sqrt n * |aa n j p| * Ccut j y' := h1
    _ ≤ Real.sqrt n * |aa n j p| * (Cg / n * ‖y' - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Defect ====================

section

/-!
# Two disjoint groups of slots annihilate a feature and its derivatives

Zhou, Suzuki, arXiv:2611.05813, proof of Lemma A.2 (p. 91): a summand of the derivative of a
tensor power changes only one tensor factor, so one of the two sets of factors assigned to a point
is left unchanged. Here the same fact is obtained without a formula for the derivative: for a point `y` in the support of the cutoff and two disjoint groups of slots with
projections `R₁`, `R₂` onto the directions of `y`,

`‖(1 − R₁)(1 − R₂) Φ_{j,p}(y')‖² = c(y')² (1 − θ₁²)(1 − θ₂²) = O(‖y' − y‖⁴)`,

because `1 − θ_k = O(‖y' − y‖²)` (the directions `y_l / ‖y_l‖` are locally Lipschitz). By
`quad_vanish`, `(1 − R₁)(1 − R₂)` annihilates the feature at `y` and all its derivatives.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

/-- `|1 − Π t| ≤ Σ |1 − t|` for factors of absolute value at most `1`. -/
lemma abs_one_sub_prod_le (l : List ℝ) (h : ∀ t ∈ l, |t| ≤ 1) :
    |1 - l.prod| ≤ (l.map fun t => |1 - t|).sum ∧ |l.prod| ≤ 1 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨ih1, ih2⟩ := ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    have ht := h t List.mem_cons_self
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    constructor
    · have e : 1 - t * l.prod = (1 - t) + t * (1 - l.prod) := by ring
      have h1 : |t * (1 - l.prod)| ≤ (l.map fun t => |1 - t|).sum := by
        rw [abs_mul]
        have h2 := mul_le_mul ht ih1 (abs_nonneg _) zero_le_one
        linarith
      rw [e]
      exact (abs_add_le _ _).trans (by linarith)
    · rw [abs_mul]
      calc |t| * |l.prod| ≤ 1 * 1 := mul_le_mul ht ih2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1

variable {n : ℕ}

lemma Ccut_le_one (j : Lvl n) (x : Point (dn n)) : Ccut j x ≤ 1 :=
  Finset.prod_le_one (fun _ _ => chiCut_nonneg _) (fun _ _ => chiCut_le_one _)

lemma vfield_isUnitVec (j : Lvl n) (p : Deg n) {y : Point (dn n)}
    (hy : ∀ l : Lvl n, j ≤ l → blk y l ≠ 0) (m : Fin (p.1 * S n j)) :
    IsUnitVec (vfield j p y m) := by
  have hl : lvl j p m < hh n + 1 := Nat.lt_succ_of_le (lvl_le j p m)
  exact uvec_isUnitVec y hl (hy ⟨lvl j p m, hl⟩ (le_lvl j p m))

/-- **The complements of two disjoint groups annihilate the feature and its derivatives.** -/
theorem feat_defect (j : Lvl n) (p : Deg n) {y : Point (dn n)} (hy : Ccut j y ≠ 0)
    {g₁ g₂ : List (Fin (p.1 * S n j))} (h₁ : g₁.Nodup) (h₂ : g₂.Nodup)
    (hd : ∀ m ∈ g₁, m ∉ g₂) :
    (1 - slotProd g₁ (vfield j p y))
        ((1 - slotProd g₂ (vfield j p y)) (blockProj j p (feat j p y))) = 0 ∧
      ∀ v, (1 - slotProd g₁ (vfield j p y))
        ((1 - slotProd g₂ (vfield j p y)) (blockProj j p (fderiv ℝ (feat j p) y v))) = 0 := by
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : Coef n →ₗ[ℝ] Ten (Fin (p.1 * S n j)) n,
      Λ₀ = ((1 - slotProd g₁ (vfield j p y)) * (1 - slotProd g₂ (vfield j p y))) ∘ₗ
        blockProj j p := ⟨_, rfl⟩
  have happ : ∀ Z, Λ₀ Z = (1 - slotProd g₁ (vfield j p y))
      ((1 - slotProd g₂ (vfield j p y)) (blockProj j p Z)) := by
    intro Z
    rw [hΛ₀]
    rfl
  have hyb : ∀ l : Lvl n, j ≤ l → blk y l ≠ 0 := fun l hl => blk_ne_zero_of_Ccut_ne hy hl
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ l : Lvl n, 2 / ‖blk y l‖ ^ 2 := ⟨_, rfl⟩
  have hDl : ∀ l : Lvl n, 2 / ‖blk y l‖ ^ 2 ≤ D := by
    intro l
    rw [hD]
    exact Finset.single_le_sum (f := fun l : Lvl n => 2 / ‖blk y l‖ ^ 2)
      (fun l _ => by positivity) (Finset.mem_univ l)
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact Finset.sum_nonneg fun l _ => by positivity
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ, Lg = (g₁.length : ℝ) + g₂.length := ⟨_, rfl⟩
  have hLg1 : (g₁.length : ℝ) ≤ Lg := by
    rw [hLg]
    have : (0 : ℝ) ≤ g₂.length := Nat.cast_nonneg _
    linarith
  have hLg2 : (g₂.length : ℝ) ≤ Lg := by
    rw [hLg]
    have : (0 : ℝ) ≤ g₁.length := Nat.cast_nonneg _
    linarith
  have hev : ∀ᶠ y' in nhds y, ∀ l : Lvl n, j ≤ l → blk y' l ≠ 0 := by
    rw [Filter.eventually_all]
    intro l
    by_cases hl : j ≤ l
    · have hmem : Metric.ball y ‖blk y l‖ ∈ nhds y :=
        Metric.ball_mem_nhds y (norm_pos_iff.2 (hyb l hl))
      filter_upwards [hmem] with y' hy' _ h0
      rw [Metric.mem_ball, dist_eq_norm] at hy'
      have h1 := norm_blk_sub_le y y' l
      rw [h0, zero_sub, norm_neg] at h1
      linarith
    · exact Filter.Eventually.of_forall fun y' h => absurd h hl
  have hq := quad_vanish (feat j p) (LinearMap.toContinuousLinearMap Λ₀) y
    (Real.sqrt n * |aa n j p| * (2 * Lg * D)) ?_
  · constructor
    · have h := hq.1
      rw [LinearMap.coe_toContinuousLinearMap', happ] at h
      exact h
    · intro v
      have h := hq.2 v
      rw [LinearMap.coe_toContinuousLinearMap', happ] at h
      exact h
  filter_upwards [hev] with y' hy'b
  rw [LinearMap.coe_toContinuousLinearMap', happ, blockProj_feat_self, map_smul, map_smul,
    norm_smul, Real.norm_eq_abs]
  have hw := vfield_isUnitVec j p hyb
  have hv := vfield_isUnitVec j p hy'b
  have hsq := norm_sq_double_defect h₁ h₂ hd (fun m _ => hw m) (fun m _ => hw m) hv
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ‖y' - y‖ := ⟨_, rfl⟩
  rw [← hδ]
  -- one factor of a group
  have hfac : ∀ m, |∑ c, vfield j p y m c * vfield j p y' m c| ≤ 1 ∧
      |1 - ∑ c, vfield j p y m c * vfield j p y' m c| ≤ D * δ ^ 2 := by
    intro m
    have hl : lvl j p m < hh n + 1 := Nat.lt_succ_of_le (lvl_le j p m)
    have hjl : j ≤ (⟨lvl j p m, hl⟩ : Lvl n) := le_lvl j p m
    have e : ∑ c, vfield j p y m c * vfield j p y' m c =
        ⟪dir y ⟨lvl j p m, hl⟩, dir y' ⟨lvl j p m, hl⟩⟫ := sum_uvec_mul y y' hl
    have hu := norm_dir (hyb _ hjl)
    have hu' := norm_dir (hy'b _ hjl)
    rw [e]
    constructor
    · have h := abs_real_inner_le_norm (dir y ⟨lvl j p m, hl⟩) (dir y' ⟨lvl j p m, hl⟩)
      rwa [hu, hu', one_mul] at h
    · rw [inner_eq_of_unit hu hu']
      have h1 := norm_dir_sub_le (hyb _ hjl) (hy'b _ hjl)
      have hbn : 0 < ‖blk y ⟨lvl j p m, hl⟩‖ := norm_pos_iff.2 (hyb _ hjl)
      have h2 : ‖dir y' ⟨lvl j p m, hl⟩ - dir y ⟨lvl j p m, hl⟩‖ ^ 2 ≤
          (2 * ‖y' - y‖ / ‖blk y ⟨lvl j p m, hl⟩‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (2 * ‖y' - y‖ / ‖blk y ⟨lvl j p m, hl⟩‖) ^ 2 / 2 =
          2 / ‖blk y ⟨lvl j p m, hl⟩‖ ^ 2 * δ ^ 2 := by
        rw [hδ]
        ring
      have h4 := mul_le_mul_of_nonneg_right (hDl ⟨lvl j p m, hl⟩) (sq_nonneg δ)
      have e2 : 1 - (1 - ‖dir y' ⟨lvl j p m, hl⟩ - dir y ⟨lvl j p m, hl⟩‖ ^ 2 / 2) =
          ‖dir y' ⟨lvl j p m, hl⟩ - dir y ⟨lvl j p m, hl⟩‖ ^ 2 / 2 := by ring
      rw [e2, abs_of_nonneg (by positivity)]
      linarith
  -- one group
  have hθ : ∀ g : List (Fin (p.1 * S n j)), (g.length : ℝ) ≤ Lg →
      0 ≤ 1 - (g.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c).prod ^ 2 ∧
        1 - (g.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c).prod ^ 2 ≤
          2 * Lg * D * δ ^ 2 := by
    intro g hg
    have hprod := abs_one_sub_prod_le
      (g.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c) (by
        intro t ht
        obtain ⟨m, _, rfl⟩ := List.mem_map.1 ht
        exact (hfac m).1)
    have hsum : ((g.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c).map
        fun t => |1 - t|).sum ≤ g.length * (D * δ ^ 2) := by
      have h7 := List.sum_le_card_nsmul
        ((g.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c).map fun t => |1 - t|)
        (D * δ ^ 2) (by
          intro x hx
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
          obtain ⟨m, _, rfl⟩ := List.mem_map.1 ht
          exact (hfac m).2)
      rw [List.length_map, List.length_map, nsmul_eq_mul] at h7
      exact h7
    obtain ⟨θ, hθd⟩ : ∃ θ : ℝ,
        θ = (g.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c).prod := ⟨_, rfl⟩
    rw [← hθd] at hprod ⊢
    have hθ1 := abs_le.1 hprod.2
    have hθ2 := (abs_le.1 (hprod.1.trans hsum)).2
    have hDδ : 0 ≤ D * δ ^ 2 := mul_nonneg hD0 (sq_nonneg δ)
    have hθ4 : 1 - θ ≤ Lg * (D * δ ^ 2) := hθ2.trans (mul_le_mul_of_nonneg_right hg hDδ)
    have hθ3 : 0 ≤ 1 - θ := by linarith [hθ1.2]
    have hθ5 : 0 ≤ 1 + θ := by linarith [hθ1.1]
    constructor
    · nlinarith [mul_nonneg hθ3 hθ5]
    · nlinarith [mul_le_mul_of_nonneg_left (by linarith [hθ1.2] : 1 + θ ≤ 2) hθ3]
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : ℝ,
      P₁ = 1 - (g₁.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c).prod ^ 2 := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P₂ : ℝ,
      P₂ = 1 - (g₂.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c).prod ^ 2 := ⟨_, rfl⟩
  have hb₁ := hθ g₁ hLg1
  have hb₂ := hθ g₂ hLg2
  rw [← hP₁] at hb₁
  rw [← hP₂] at hb₂
  rw [← hP₁, ← hP₂] at hsq
  have hB0 : 0 ≤ 2 * Lg * D * δ ^ 2 := hb₁.1.trans hb₁.2
  have hW : ‖(1 - slotProd g₁ (vfield j p y))
      ((1 - slotProd g₂ (vfield j p y)) (pureT (vfield j p y')))‖ ≤ 2 * Lg * D * δ ^ 2 := by
    refine le_of_sq_le_sq ?_ hB0
    rw [hsq, sq]
    exact mul_le_mul hb₁.2 hb₂.2 hb₂.1 hB0
  have hc : |Real.sqrt n * aa n j p * Ccut j y'| ≤ Real.sqrt n * |aa n j p| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Ccut_nonneg j y')]
    exact mul_le_of_le_one_right (by positivity) (Ccut_le_one j y')
  calc |Real.sqrt n * aa n j p * Ccut j y'| *
        ‖(1 - slotProd g₁ (vfield j p y))
          ((1 - slotProd g₂ (vfield j p y)) (pureT (vfield j p y')))‖
      ≤ Real.sqrt n * |aa n j p| * (2 * Lg * D * δ ^ 2) :=
        mul_le_mul hc hW (norm_nonneg _) (by positivity)
    _ = Real.sqrt n * |aa n j p| * (2 * Lg * D) * δ ^ 2 := by ring

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Lemma58 ====================

section

/-!
# Lemma 5.8: locality of the measurements of earlier fields

Zhou, Suzuki, arXiv:2611.05813, Lemma 5.8 (p. 43), with Lemma 5.7 = Lemma A.2 and Lemma A.1
(Appendix A, pp. 90–92). For `j < i` the feature `Φ_{j,p}` is, in its block, a multiple of a pure
tensor in which the directions of the levels `≥ i` appear as `ψ_i^{⊗N}`, `N = p K^{i−j} ≥ 4K`.
With `k' = ⌊K/(st)⌋`, the slots of these levels contain `4st` disjoint chunks, each a copy of the
slots of `ψ_i^{⊗k'}` (`chunkSlot`). The chunks are assigned to the pairs of a point of `B`, a
point of `A` and two signs, and `slot_angle` gives, block by block,

`|⟨X, Y⟩| ≤ 2 √(st) |⟨ψ_i(x), ψ_i(y)⟩|^{k'} ‖X‖ ‖Y‖ ≤ 2 √(st) e^{−K r²/(4st)} ‖X‖ ‖Y‖`.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## The inner product of two tensors `ψ_i` -/

lemma psi_eq_pureT (i : Lvl n) (x : Point (dn n)) :
    psi i x = pureT (fun m : Fin (S n i) => uvec x ((i : ℕ) + slotLevel (KK n) (m : ℕ))) := rfl

/-- A product over the slots of `ψ_i` of a function of the level. -/
lemma prod_slotLevel (i : Lvl n) (F : ℕ → ℝ) :
    ∏ m : Fin (S n i), F (slotLevel (KK n) (m : ℕ)) =
      ∏ l' : Fin (hh n - i + 1), F l' ^ (KK n ^ (l' : ℕ)) := by
  have hS : ∑ l' : Fin (hh n - i + 1), KK n ^ (l' : ℕ) = S n i :=
    Fin.sum_univ_eq_sum_range (fun k => KK n ^ k) _
  let e : (Σ l' : Fin (hh n - i + 1), Fin (KK n ^ (l' : ℕ))) ≃ Fin (S n i) :=
    finSigmaFinEquiv.trans (finCongr hS)
  have he : ∀ z, ((e z : Fin (S n i)) : ℕ) = sig (KK n) z.1 + z.2 := by
    intro z
    show ((finSigmaFinEquiv z : Fin (∑ l' : Fin (hh n - i + 1), KK n ^ (l' : ℕ))) : ℕ) = _
    rw [finSigmaFinEquiv_apply]
    congr 1
    simp only [Fin.val_castLE]
    exact Fin.sum_univ_eq_sum_range (fun k => KK n ^ k) _
  rw [← Equiv.prod_comp e, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun l' _ => ?_
  have h : ∀ c : Fin (KK n ^ (l' : ℕ)),
      F (slotLevel (KK n) ((e ⟨l', c⟩ : Fin (S n i)) : ℕ)) = F l' := by
    intro c
    rw [he, slotLevel_sig_add (one_le_KK n) _ _ c.2]
  simp_rw [h]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma inner_psi (i : Lvl n) (x y : Point (dn n)) :
    ⟪psi i x, psi i y⟫ = ∏ l' : Fin (hh n - i + 1),
      (∑ c, uvec x ((i : ℕ) + l') c * uvec y ((i : ℕ) + l') c) ^ (KK n ^ (l' : ℕ)) := by
  rw [psi_eq_pureT, psi_eq_pureT, inner_pureT]
  exact prod_slotLevel i fun l => ∑ c, uvec x ((i : ℕ) + l) c * uvec y ((i : ℕ) + l) c

lemma norm_psi {i : Lvl n} {x : Point (dn n)} (hx : Ccut i x ≠ 0) : ‖psi i x‖ = 1 := by
  rw [psi_eq_pureT]
  refine norm_pureT fun m => ?_
  have h1 : slotLevel (KK n) (m : ℕ) ≤ hh n - i :=
    slotLevel_le _ _ (by rw [← S_eq_sig]; exact m.2)
  have h2 : (i : ℕ) ≤ hh n := Nat.lt_succ_iff.1 i.2
  have hl : (i : ℕ) + slotLevel (KK n) (m : ℕ) < hh n + 1 := by omega
  exact uvec_isUnitVec x hl
    (blk_ne_zero_of_Ccut_ne hx (l := ⟨(i : ℕ) + slotLevel (KK n) (m : ℕ), hl⟩)
      (Nat.le_add_right _ _))

/-- The separation hypothesis bounds the inner product of the two tensors. -/
lemma abs_inner_psi_le {i : Lvl n} {x y : Point (dn n)} (hx : Ccut i x ≠ 0) (hy : Ccut i y ≠ 0)
    {r : ℝ} (hr : 0 < r) (h1 : r ≤ ‖psi i x - psi i y‖) (h2 : r ≤ ‖psi i x + psi i y‖) :
    |⟪psi i x, psi i y⟫| ≤ 1 - r ^ 2 / 2 := by
  have hnx := norm_psi hx
  have hny := norm_psi hy
  have e1 := norm_sub_sq_real (psi i x) (psi i y)
  have e2 := norm_add_sq_real (psi i x) (psi i y)
  rw [hnx, hny] at e1 e2
  have h3 : r ^ 2 ≤ ‖psi i x - psi i y‖ ^ 2 := pow_le_pow_left₀ hr.le h1 2
  have h4 : r ^ 2 ≤ ‖psi i x + psi i y‖ ^ 2 := pow_le_pow_left₀ hr.le h2 2
  rw [abs_le]
  constructor <;> linarith

/-! ## The decay along one chunk -/

section Chunk

variable {i j : Lvl n} (hji : j < i) (p : Deg n) {ts k' : ℕ} (hk : ts * k' ≤ KK n)

/-- The list of slots of the chunk `(e, q)`. -/
noncomputable def chunkList (e : Fin (2 * 2)) (q : Fin ts) : List (Fin (p.1 * S n j)) :=
  (Finset.univ : Finset (ChunkIdx n i k')).toList.map (chunkSlot hji p hk e q)

lemma nodup_chunkList (e : Fin (2 * 2)) (q : Fin ts) : (chunkList hji p hk e q).Nodup :=
  (Finset.nodup_toList _).map fun _ _ h => (chunkSlot_injective hji p hk h).2.2

lemma mem_chunkList {e : Fin (2 * 2)} {q : Fin ts} {m : Fin (p.1 * S n j)}
    (hm : m ∈ chunkList hji p hk e q) : ∃ z, chunkSlot hji p hk e q z = m := by
  obtain ⟨z, _, hz⟩ := List.mem_map.1 hm
  exact ⟨z, hz⟩

lemma chunkList_disjoint {e e' : Fin (2 * 2)} {q q' : Fin ts} (hne : (e, q) ≠ (e', q'))
    {m : Fin (p.1 * S n j)} (hm : m ∈ chunkList hji p hk e q) :
    m ∉ chunkList hji p hk e' q' := by
  intro hm'
  obtain ⟨z, hz⟩ := mem_chunkList hji p hk hm
  obtain ⟨z', hz'⟩ := mem_chunkList hji p hk hm'
  have h := chunkSlot_injective hji p hk (hz.trans hz'.symm)
  exact hne (Prod.ext h.1 h.2.1)

/-- Along a chunk the product of the inner products of the directions is the `k'`-th power of
the inner product of the two tensors `ψ_i`. -/
lemma prod_chunkList (e : Fin (2 * 2)) (q : Fin ts) (x y : Point (dn n)) :
    ((chunkList hji p hk e q).map
        fun m => |∑ c, vfield j p x m c * vfield j p y m c|).prod =
      |⟪psi i x, psi i y⟫| ^ k' := by
  unfold chunkList
  rw [List.map_map, Finset.prod_map_toList]
  have h : ∀ z : ChunkIdx n i k',
      ((fun m => |∑ c, vfield j p x m c * vfield j p y m c|) ∘ chunkSlot hji p hk e q) z =
        |∑ c, uvec x ((i : ℕ) + z.1) c * uvec y ((i : ℕ) + z.1) c| := by
    intro z
    show |∑ c, uvec x (lvl j p (chunkSlot hji p hk e q z)) c *
      uvec y (lvl j p (chunkSlot hji p hk e q z)) c| = _
    rw [lvl_chunkSlot]
  rw [Finset.prod_congr rfl fun z _ => h z, Fintype.prod_sigma, inner_psi, Finset.abs_prod,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun l' _ => ?_
  dsimp only
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_pow, ← pow_mul, mul_comm]

end Chunk

/-! ## The generators of the observation span in one block -/

/-- In block `(j, p)` a generator of `obsSpan i A` vanishes, unless `j < i` and it is the feature
`Φ_{j,p}` or one of its derivatives at a point of `A` in the support of the cutoff `C_j`. -/
lemma blockProj_gen (i j : Lvl n) (p : Deg n) (A : Set (Point (dn n))) {a : Coef n}
    (ha : ∃ (j' : Lvl n) (p' : Deg n) (x : Point (dn n)), j' < i ∧ x ∈ A ∧
      (a = feat j' p' x ∨ ∃ v : Point (dn n), a = fderiv ℝ (feat j' p') x v)) :
    blockProj j p a = 0 ∨ ∃ x ∈ A, Ccut j x ≠ 0 ∧ j < i ∧
      (a = feat j p x ∨ ∃ v : Point (dn n), a = fderiv ℝ (feat j p) x v) := by
  obtain ⟨j', p', x, hj', hxA, hcase⟩ := ha
  by_cases hb : (j, p) = (j', p')
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hb
    by_cases hC : Ccut j x = 0
    · left
      obtain ⟨h0, h1⟩ := feat_zero_of_Ccut j p hC
      rcases hcase with rfl | ⟨v, rfl⟩
      · rw [h0, map_zero]
      · rw [h1 v, map_zero]
    · exact Or.inr ⟨x, hxA, hC, hj', hcase⟩
  · left
    rcases hcase with rfl | ⟨v, rfl⟩
    · exact blockProj_feat_ne hb x
    · have hq := quad_vanish (feat j' p') (LinearMap.toContinuousLinearMap (blockProj j p)) x 0
        (Filter.Eventually.of_forall fun y' => by
          rw [LinearMap.coe_toContinuousLinearMap', blockProj_feat_ne hb y', norm_zero, zero_mul])
      have h := hq.2 v
      rwa [LinearMap.coe_toContinuousLinearMap'] at h

/-! ## The estimate in one block -/

/-- The exponent: `k' = ⌊K/(ts)⌋ ≥ K/(2ts)`. -/
lemma pow_le_exp_of_div {K s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : 2 * s * t ≤ K) {r a : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ 1 - r ^ 2 / 2) :
    a ^ (K / (t * s)) ≤ Real.exp (-((K : ℝ) * r ^ 2 / (4 * s * t))) := by
  have hts : 0 < t * s := Nat.mul_pos ht hs
  have h1 : K < t * s * (K / (t * s)) + t * s := by
    have := Nat.lt_mul_div_succ K hts
    rwa [mul_add, mul_one] at this
  have h2 : 2 * (t * s) ≤ K := by
    have : 2 * (t * s) = 2 * s * t := by ring
    omega
  have h3 : K ≤ 2 * (t * s * (K / (t * s))) := by omega
  have h4 : (K : ℝ) ≤ 2 * ((t : ℝ) * s * ((K / (t * s) : ℕ) : ℝ)) := by exact_mod_cast h3
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  calc a ^ (K / (t * s)) ≤ (1 - r ^ 2 / 2) ^ (K / (t * s)) := pow_le_pow_left₀ ha0 ha _
    _ ≤ Real.exp (-(r ^ 2 / 2)) ^ (K / (t * s)) := by
        refine pow_le_pow_left₀ (ha0.trans ha) ?_ _
        have := Real.add_one_le_exp (-(r ^ 2 / 2))
        linarith
    _ = Real.exp (((K / (t * s) : ℕ) : ℝ) * -(r ^ 2 / 2)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-((K : ℝ) * r ^ 2 / (4 * s * t))) := by
        refine Real.exp_le_exp.2 ?_
        have h5 : (K : ℝ) * r ^ 2 / (4 * s * t) ≤ ((K / (t * s) : ℕ) : ℝ) * (r ^ 2 / 2) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg r)]
        linarith

/-- **Lemma 5.8, as a bound for inner products.** -/
theorem obsSpan_inner_le (i : Lvl n) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : 2 * s * t ≤ KK n) {r : ℝ} (hr : 0 < r) (A B : Finset (Point (dn n)))
    (hA : A.card ≤ s) (hB : B.card ≤ t)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, 0 < Ccut i x * Ccut i y →
      r ≤ ‖psi i x - psi i y‖ ∧ r ≤ ‖psi i x + psi i y‖)
    {X Y : Coef n} (hX : X ∈ obsSpan i (A : Set (Point (dn n))))
    (hY : Y ∈ obsSpan i (B : Set (Point (dn n)))) :
    |⟪X, Y⟫| ≤ 2 * Real.sqrt ((s : ℝ) * t) *
      Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t))) * ‖X‖ * ‖Y‖ := by
  classical
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t))) := ⟨_, rfl⟩
  rw [← hη]
  have hη0 : 0 ≤ η := by rw [hη]; exact (Real.exp_pos _).le
  -- the points in the support of the cutoff
  obtain ⟨A', hA'⟩ : ∃ A' : Finset (Point (dn n)), A' = A.filter fun x => Ccut i x ≠ 0 := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Finset (Point (dn n)), B' = B.filter fun y => Ccut i y ≠ 0 := ⟨_, rfl⟩
  have hA'iff : ∀ x : Point (dn n), x ∈ A' ↔ x ∈ A ∧ Ccut i x ≠ 0 := fun x => by
    rw [hA', Finset.mem_filter]
  have hB'iff : ∀ y : Point (dn n), y ∈ B' ↔ y ∈ B ∧ Ccut i y ≠ 0 := fun y => by
    rw [hB', Finset.mem_filter]
  have hA'mem : ∀ x : {x // x ∈ A'}, x.1 ∈ A ∧ Ccut i x.1 ≠ 0 := fun x => (hA'iff x.1).1 x.2
  have hB'mem : ∀ y : {y // y ∈ B'}, y.1 ∈ B ∧ Ccut i y.1 ≠ 0 := fun y => (hB'iff y.1).1 y.2
  have hcA : Fintype.card {x // x ∈ A'} ≤ s := by
    rw [Fintype.card_coe, hA']
    exact (Finset.card_filter_le _ _).trans hA
  have hcB : Fintype.card {y // y ∈ B'} ≤ t := by
    rw [Fintype.card_coe, hB']
    exact (Finset.card_filter_le _ _).trans hB
  obtain ⟨ιA⟩ : Nonempty (Function.Embedding {x // x ∈ A'} (Fin s)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  obtain ⟨ιB⟩ : Nonempty (Function.Embedding {y // y ∈ B'} (Fin t)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  have hk : t * s * (KK n / (t * s)) ≤ KK n := Nat.mul_div_le _ _
  -- the estimate in each block
  have hblock : ∀ b : Lvl n × Deg n, |⟪blockProj b.1 b.2 X, blockProj b.1 b.2 Y⟫| ≤
      2 * Real.sqrt ((s : ℝ) * t) * η * (‖blockProj b.1 b.2 X‖ * ‖blockProj b.1 b.2 Y‖) := by
    rintro ⟨j, p⟩
    show |⟪blockProj j p X, blockProj j p Y⟫| ≤
      2 * Real.sqrt ((s : ℝ) * t) * η * (‖blockProj j p X‖ * ‖blockProj j p Y‖)
    by_cases hji : j < i
    · -- the chunks
      obtain ⟨ch, hch⟩ : ∃ ch : {y // y ∈ B'} × Fin 2 → {x // x ∈ A'} × Fin 2 →
          List (Fin (p.1 * S n j)), ch = fun g h => chunkList hji p hk
            (finProdFinEquiv (g.2, h.2)) (finProdFinEquiv (ιB g.1, ιA h.1)) := ⟨_, rfl⟩
      have hnd : ∀ g h, (ch g h).Nodup := fun g h => by
        rw [hch]
        exact nodup_chunkList hji p hk _ _
      have hdisj : ∀ g h g' h', (g, h) ≠ (g', h') → ∀ m ∈ ch g h, m ∉ ch g' h' := by
        intro g h g' h' hne m hm
        rw [hch] at hm ⊢
        refine chunkList_disjoint hji p hk (fun e => hne ?_) hm
        have e1 := finProdFinEquiv.injective (Prod.ext_iff.1 e).1
        have e2 := finProdFinEquiv.injective (Prod.ext_iff.1 e).2
        have e3 := ιB.injective (Prod.ext_iff.1 e2).1
        have e4 := ιA.injective (Prod.ext_iff.1 e2).2
        exact Prod.ext (Prod.ext e3 (Prod.ext_iff.1 e1).1) (Prod.ext e4 (Prod.ext_iff.1 e1).2)
      have hunit : ∀ (w : Point (dn n)), Ccut i w ≠ 0 → ∀ g h, ∀ m ∈ ch g h,
          IsUnitVec (vfield j p w m) := by
        intro w hw g h m hm
        rw [hch] at hm
        obtain ⟨z, rfl⟩ := mem_chunkList hji p hk hm
        have hl : lvl j p (chunkSlot hji p hk (finProdFinEquiv (g.2, h.2))
            (finProdFinEquiv (ιB g.1, ιA h.1)) z) < hh n + 1 :=
          Nat.lt_succ_of_le (lvl_le j p _)
        refine uvec_isUnitVec w hl (blk_ne_zero_of_Ccut_ne hw ?_)
        show (i : ℕ) ≤ lvl j p _
        rw [lvl_chunkSlot]
        exact Nat.le_add_right _ _
      have hdecay : ∀ g h, ((ch g h).map fun m =>
          |∑ c, vfield j p h.1.1 m c * vfield j p g.1.1 m c|).prod ≤ η := by
        intro g h
        rw [hch, prod_chunkList, hη]
        have hx := hA'mem h.1
        have hy := hB'mem g.1
        have hpos : 0 < Ccut i h.1.1 * Ccut i g.1.1 :=
          mul_pos (lt_of_le_of_ne (Ccut_nonneg i _) (Ne.symm hx.2))
            (lt_of_le_of_ne (Ccut_nonneg i _) (Ne.symm hy.2))
        obtain ⟨h1, h2⟩ := hsep _ hx.1 _ hy.1 hpos
        exact pow_le_exp_of_div hs ht hst (abs_nonneg _) (abs_inner_psi_le hx.2 hy.2 hr h1 h2)
      have hgd : ∀ (y : {y // y ∈ B'}), ∀ m ∈ grp ch (y, 0), m ∉ grp ch (y, 1) := by
        intro y m hm hm'
        obtain ⟨h, hh'⟩ := (mem_grp ch (y, 0) m).1 hm
        obtain ⟨h', hh''⟩ := (mem_grp ch (y, 1) m).1 hm'
        exact hdisj (y, 0) h (y, 1) h' (by simp) m hh' hh''
      -- `Y` in the block
      have hYb : blockProj j p Y ∈ Submodule.span ℝ {Z : Ten (Fin (p.1 * S n j)) n |
          ∃ y : {y // y ∈ B'}, (1 - slotProd (grp ch (y, 0)) (vfield j p y.1))
            ((1 - slotProd (grp ch (y, 1)) (vfield j p y.1)) Z) = 0} := by
        have hle : obsSpan i (B : Set (Point (dn n))) ≤ (Submodule.span ℝ
            {Z : Ten (Fin (p.1 * S n j)) n | ∃ y : {y // y ∈ B'},
              (1 - slotProd (grp ch (y, 0)) (vfield j p y.1))
                ((1 - slotProd (grp ch (y, 1)) (vfield j p y.1)) Z) = 0}).comap
            (blockProj j p) := by
          unfold obsSpan
          rw [Submodule.span_le]
          intro a ha
          rw [SetLike.mem_coe, Submodule.mem_comap]
          rcases blockProj_gen i j p (B : Set (Point (dn n))) ha with h0 | ⟨y, hyB, hC, _, hc⟩
          · rw [h0]
            exact Submodule.zero_mem _
          · have hyB' : y ∈ B' := (hB'iff y).2 ⟨hyB, Ccut_ne_of_le hji.le hC⟩
            have hfd := feat_defect j p hC (nodup_grp hnd hdisj (⟨y, hyB'⟩, 0))
              (nodup_grp hnd hdisj (⟨y, hyB'⟩, 1)) (hgd ⟨y, hyB'⟩)
            refine Submodule.subset_span ⟨⟨y, hyB'⟩, ?_⟩
            rcases hc with rfl | ⟨v, rfl⟩
            · exact hfd.1
            · exact hfd.2 v
        exact hle hY
      -- `X` in the block
      have hXb : blockProj j p X ∈ Submodule.span ℝ {Z : Ten (Fin (p.1 * S n j)) n |
          ∃ x : {x // x ∈ A'}, ∀ g : {y // y ∈ B'} × Fin 2,
            (1 - slotProd (ch g (x, 0)) (vfield j p x.1))
              ((1 - slotProd (ch g (x, 1)) (vfield j p x.1)) Z) = 0} := by
        have hle : obsSpan i (A : Set (Point (dn n))) ≤ (Submodule.span ℝ
            {Z : Ten (Fin (p.1 * S n j)) n | ∃ x : {x // x ∈ A'},
              ∀ g : {y // y ∈ B'} × Fin 2, (1 - slotProd (ch g (x, 0)) (vfield j p x.1))
                ((1 - slotProd (ch g (x, 1)) (vfield j p x.1)) Z) = 0}).comap
            (blockProj j p) := by
          unfold obsSpan
          rw [Submodule.span_le]
          intro a ha
          rw [SetLike.mem_coe, Submodule.mem_comap]
          rcases blockProj_gen i j p (A : Set (Point (dn n))) ha with h0 | ⟨x, hxA, hC, _, hc⟩
          · rw [h0]
            exact Submodule.zero_mem _
          · have hxA' : x ∈ A' := (hA'iff x).2 ⟨hxA, Ccut_ne_of_le hji.le hC⟩
            refine Submodule.subset_span ⟨⟨x, hxA'⟩, fun g => ?_⟩
            have hfd := feat_defect j p hC (hnd g (⟨x, hxA'⟩, 0)) (hnd g (⟨x, hxA'⟩, 1))
              (hdisj g (⟨x, hxA'⟩, 0) g (⟨x, hxA'⟩, 1) (by simp))
            rcases hc with rfl | ⟨v, rfl⟩
            · exact hfd.1
            · exact hfd.2 v
        exact hle hX
      have hang := slot_angle (fun x : {x // x ∈ A'} => vfield j p x.1)
        (fun y : {y // y ∈ B'} => vfield j p y.1) ch hnd hdisj
        (fun g h m hm => hunit h.1.1 (hA'mem h.1).2 g h m hm)
        (fun g h m hm => hunit g.1.1 (hB'mem g.1).2 g h m hm) hdecay
        (blockProj j p X) (blockProj j p Y) hYb hXb
      -- from the squares to the absolute value
      obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ‖blockProj j p X‖ * ‖blockProj j p Y‖ := ⟨_, rfl⟩
      have hu0 : 0 ≤ u := by rw [hu]; positivity
      rw [← hu]
      have hcard : ((2 * Fintype.card {y // y ∈ B'} : ℕ) : ℝ) *
          ((2 * Fintype.card {x // x ∈ A'} : ℕ) : ℝ) ≤ 4 * ((s : ℝ) * t) := by
        have h1 : ((Fintype.card {y // y ∈ B'} : ℕ) : ℝ) ≤ t := by exact_mod_cast hcB
        have h2 : ((Fintype.card {x // x ∈ A'} : ℕ) : ℝ) ≤ s := by exact_mod_cast hcA
        have h3 : (0 : ℝ) ≤ (Fintype.card {x // x ∈ A'} : ℕ) := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
        push_cast
        nlinarith [mul_le_mul h1 h2 h3 h4]
      have hsq : ⟪blockProj j p X, blockProj j p Y⟫ ^ 2 ≤
          (2 * Real.sqrt ((s : ℝ) * t) * η * u) ^ 2 := by
        have e : (2 * Real.sqrt ((s : ℝ) * t) * η * u) ^ 2 = 4 * ((s : ℝ) * t) * η ^ 2 * u ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring
        rw [e]
        calc ⟪blockProj j p X, blockProj j p Y⟫ ^ 2
            ≤ ((2 * Fintype.card {y // y ∈ B'} : ℕ) : ℝ) *
                ((2 * Fintype.card {x // x ∈ A'} : ℕ) : ℝ) * η ^ 2 *
                ‖blockProj j p X‖ ^ 2 * ‖blockProj j p Y‖ ^ 2 := hang
          _ = ((2 * Fintype.card {y // y ∈ B'} : ℕ) : ℝ) *
                ((2 * Fintype.card {x // x ∈ A'} : ℕ) : ℝ) * (η ^ 2 * u ^ 2) := by
              rw [hu]; ring
          _ ≤ 4 * ((s : ℝ) * t) * (η ^ 2 * u ^ 2) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring
      exact abs_le_of_sq_le_sq hsq (by positivity)
    · -- no generator lives in a block with `j ≥ i`
      have hle : obsSpan i (A : Set (Point (dn n))) ≤ LinearMap.ker (blockProj j p) := by
        unfold obsSpan
        rw [Submodule.span_le]
        intro a ha
        rcases blockProj_gen i j p (A : Set (Point (dn n))) ha with h0 | ⟨_, _, _, hlt, _⟩
        · exact h0
        · exact absurd hlt hji
      have h0 : blockProj j p X = 0 := hle hX
      rw [h0, inner_zero_left, abs_zero, norm_zero, zero_mul, mul_zero]
  -- sum over the blocks
  have hsum : ∑ b : Lvl n × Deg n, ‖blockProj b.1 b.2 X‖ * ‖blockProj b.1 b.2 Y‖ ≤ ‖X‖ * ‖Y‖ := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Lvl n × Deg n))
      (fun b => ‖blockProj b.1 b.2 X‖) (fun b => ‖blockProj b.1 b.2 Y‖)
    rw [← norm_sq_eq_sum_blocks, ← norm_sq_eq_sum_blocks, ← mul_pow] at h1
    exact le_of_sq_le_sq h1 (by positivity)
  rw [inner_eq_sum_blocks]
  calc |∑ b : Lvl n × Deg n, ⟪blockProj b.1 b.2 X, blockProj b.1 b.2 Y⟫|
      ≤ ∑ b : Lvl n × Deg n, |⟪blockProj b.1 b.2 X, blockProj b.1 b.2 Y⟫| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : Lvl n × Deg n, 2 * Real.sqrt ((s : ℝ) * t) * η *
          (‖blockProj b.1 b.2 X‖ * ‖blockProj b.1 b.2 Y‖) :=
        Finset.sum_le_sum fun b _ => hblock b
    _ = 2 * Real.sqrt ((s : ℝ) * t) * η *
          ∑ b : Lvl n × Deg n, ‖blockProj b.1 b.2 X‖ * ‖blockProj b.1 b.2 Y‖ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * Real.sqrt ((s : ℝ) * t) * η * (‖X‖ * ‖Y‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end SampQueryLB.Dev.Tensor

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC OAI.LogConcaveSampling SampQueryLB.Dev.Tensor

/-- **Lemma 5.8 (locality of the measurements of earlier fields).** -/
theorem lemma_5_8_main :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ (i : Lvl n) (s t : ℕ), 1 ≤ s → 1 ≤ t → 2 * s * t ≤ KK n →
      ∀ r : ℝ, 0 < r → ∀ A B : Finset (Point (dn n)), A.card ≤ s → B.card ≤ t →
        (∀ x ∈ A, ∀ y ∈ B, 0 < Ccut i x * Ccut i y →
          r ≤ ‖psi i x - psi i y‖ ∧ r ≤ ‖psi i x + psi i y‖) →
        ‖(obsSpan i (A : Set (Point (dn n)))).starProjection ∘L
            (obsSpan i (B : Set (Point (dn n)))).starProjection‖ ≤
          2 * Real.sqrt ((s : ℝ) * t) * Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t))) := by
  refine ⟨0, fun n _ i s t hs ht hst r hr A B hA hB hsep => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 2 * Real.sqrt ((s : ℝ) * t) *
      Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t))) := ⟨_, rfl⟩
  rw [← hε]
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hε0 fun w => ?_
  rw [ContinuousLinearMap.comp_apply]
  obtain ⟨Y, hYd⟩ : ∃ Y : Coef n, Y = (obsSpan i (B : Set (Point (dn n)))).starProjection w :=
    ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X : Coef n, X = (obsSpan i (A : Set (Point (dn n)))).starProjection Y :=
    ⟨_, rfl⟩
  rw [← hYd, ← hXd]
  have hYm : Y ∈ obsSpan i (B : Set (Point (dn n))) := by
    rw [hYd]; exact Submodule.starProjection_apply_mem _ _
  have hXm : X ∈ obsSpan i (A : Set (Point (dn n))) := by
    rw [hXd]; exact Submodule.starProjection_apply_mem _ _
  have hYw : ‖Y‖ ≤ ‖w‖ := by
    rw [hYd]; exact Submodule.norm_starProjection_apply_le _ _
  have hXY : ⟪X, Y⟫ = ‖X‖ ^ 2 := by
    have h1 : ⟪X, Y - X⟫ = 0 := by
      rw [hXd]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
        (Submodule.sub_starProjection_mem_orthogonal _)
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at h1
    linarith
  have hmain := obsSpan_inner_le i hs ht hst hr A B hA hB hsep hXm hYm
  rw [← hε, hXY, abs_of_nonneg (sq_nonneg _)] at hmain
  have hXle : ‖X‖ ≤ ε * ‖Y‖ := by
    rcases eq_or_lt_of_le (norm_nonneg X) with h0 | hpos
    · rw [← h0]; positivity
    · have h2 : ‖X‖ * ‖X‖ ≤ ε * ‖Y‖ * ‖X‖ := by nlinarith
      exact le_of_mul_le_mul_right h2 hpos
  exact hXle.trans (mul_le_mul_of_nonneg_left hYw hε0)

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Family.Covariance ====================

section

/-!
# The covariance of the features (Lemma 4.4)

Zhou, Suzuki, arXiv:2611.05813, Lemma 4.4 (p. 30): for all points `x`, `y`,

`⟨Φ_{i,p}(x), Φ_{i,p}(y)⟩ = n a_{i,p}² C_i(x) C_i(y) T_i(x, y)^p`,

where `T_i(x, y) = Π_{k ≥ i} ⟨x_k/‖x_k‖, y_k/‖y_k‖⟩^{K^{k−i}} = ⟨ψ_i(x), ψ_i(y)⟩` (`Tcorr_eq_inner_psi`).
Features with different indices are orthogonal (`inner_feat_ne`). Both follow from the form of
the feature in its block, a multiple of a pure tensor.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

variable {n : ℕ}

lemma inner_dir (x y : Point (dn n)) (k : Lvl n) :
    ⟪dir x k, dir y k⟫ = ⟪blk x k, blk y k⟫ / (‖blk x k‖ * ‖blk y k‖) := by
  unfold dir
  rw [real_inner_smul_left, real_inner_smul_right, div_eq_inv_mul, mul_inv, mul_assoc]

/-- `T_i(x, y) = ⟨ψ_i(x), ψ_i(y)⟩`. -/
theorem Tcorr_eq_inner_psi (i : Lvl n) (x y : Point (dn n)) :
    Tcorr i x y = ⟪psi i x, psi i y⟫ := by
  rw [inner_psi]
  unfold Tcorr
  have hi : (i : ℕ) ≤ hh n := Nat.lt_succ_iff.1 i.2
  -- reindex the levels `k ≥ i` by `l' = k − i`
  refine Finset.prod_bij'
    (fun (k : Lvl n) (hk : k ∈ Finset.univ.filter fun k : Lvl n => i ≤ k) =>
      (⟨(k : ℕ) - i, by
        have h1 : (k : ℕ) < hh n + 1 := k.2
        have h2 : (i : ℕ) ≤ k := (Finset.mem_filter.1 hk).2
        omega⟩ : Fin (hh n - i + 1)))
    (fun (l' : Fin (hh n - i + 1)) _ =>
      (⟨(i : ℕ) + l', by
        have := l'.2
        omega⟩ : Lvl n))
    (fun _ _ => Finset.mem_univ _)
    (fun l' _ => by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩)
    (fun k hk => by
      have h2 : (i : ℕ) ≤ k := (Finset.mem_filter.1 hk).2
      exact Fin.ext (by simp only []; omega))
    (fun l' _ => Fin.ext (by simp only []; omega))
    (fun k hk => ?_)
  have h2 : (i : ℕ) ≤ k := (Finset.mem_filter.1 hk).2
  have hk' : (i : ℕ) + ((k : ℕ) - i) = k := by omega
  have hl : (i : ℕ) + ((k : ℕ) - i) < hh n + 1 := by rw [hk']; exact k.2
  have e : ∑ c, uvec x ((i : ℕ) + ((k : ℕ) - i)) c * uvec y ((i : ℕ) + ((k : ℕ) - i)) c =
      ⟪dir x k, dir y k⟫ := by
    rw [sum_uvec_mul x y hl]
    have hkk : (⟨(i : ℕ) + ((k : ℕ) - i), hl⟩ : Lvl n) = k := Fin.ext hk'
    rw [hkk]
  show _ = (∑ c, uvec x ((i : ℕ) + ((k : ℕ) - i)) c * uvec y ((i : ℕ) + ((k : ℕ) - i)) c) ^
    (KK n ^ ((k : ℕ) - i))
  rw [e, inner_dir]

/-- A product over the slots of `ψ_i^{⊗p}` of a function of the level is a `p`-th power. -/
lemma prod_lvl (i : Lvl n) (p : Deg n) (F : ℕ → ℝ) :
    ∏ m : Fin (p.1 * S n i), F (lvl i p m) =
      (∏ m' : Fin (S n i), F ((i : ℕ) + slotLevel (KK n) (m' : ℕ))) ^ p.1 := by
  rw [← Equiv.prod_comp (finProdFinEquiv (m := p.1) (n := S n i)), Fintype.prod_prod_type]
  have h : ∀ (a : Fin p.1) (b : Fin (S n i)),
      F (lvl i p (finProdFinEquiv (a, b))) = F ((i : ℕ) + slotLevel (KK n) (b : ℕ)) := by
    intro a b
    unfold lvl
    have e : ((finProdFinEquiv (a, b) : Fin (p.1 * S n i)) : ℕ) % S n i = b := by
      show ((b : ℕ) + S n i * a) % S n i = b
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
    rw [e]
  simp_rw [h]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Lemma 4.4.** The covariance of the features of one index. -/
theorem inner_feat (i : Lvl n) (p : Deg n) (x y : Point (dn n)) :
    ⟪feat i p x, feat i p y⟫ =
      n * aa n i p ^ 2 * Ccut i x * Ccut i y * Tcorr i x y ^ p.1 := by
  have h1 : ⟪feat i p x, feat i p y⟫ =
      ⟪blockProj i p (feat i p x), blockProj i p (feat i p y)⟫ := by
    rw [inner_eq_sum_blocks]
    refine Finset.sum_eq_single (i, p) (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)
    rw [blockProj_feat_ne (j' := b.1) (p' := b.2) hb, inner_zero_left]
  have h2 : ⟪pureT (vfield i p x), pureT (vfield i p y)⟫ = Tcorr i x y ^ p.1 := by
    rw [inner_pureT, Tcorr_eq_inner_psi, psi_eq_pureT, psi_eq_pureT, inner_pureT]
    exact prod_lvl i p fun l => ∑ c, uvec x l c * uvec y l c
  rw [h1, blockProj_feat_self, blockProj_feat_self, real_inner_smul_left, real_inner_smul_right,
    h2]
  have hn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  calc Real.sqrt n * aa n i p * Ccut i x * (Real.sqrt n * aa n i p * Ccut i y * Tcorr i x y ^ p.1)
      = Real.sqrt n * Real.sqrt n * aa n i p ^ 2 * Ccut i x * Ccut i y * Tcorr i x y ^ p.1 := by
        ring
    _ = _ := by rw [hn]

/-- Features with different indices are orthogonal. -/
theorem inner_feat_ne {i i' : Lvl n} {p p' : Deg n} (h : (i', p') ≠ (i, p)) (x y : Point (dn n)) :
    ⟪feat i p x, feat i' p' y⟫ = 0 := by
  rw [inner_eq_sum_blocks]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b = (i, p)
  · have hb' : (b.1, b.2) ≠ (i', p') := by
      rw [hb]
      exact fun e => h e.symm
    rw [blockProj_feat_ne hb', inner_zero_right]
  · rw [blockProj_feat_ne (j' := b.1) (p' := b.2) hb, inner_zero_left]

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Family.Smooth ====================

section

/-!
# Smoothness of the features (Lemmas 4.1 and 4.3)

Zhou, Suzuki, arXiv:2611.05813, §4.1–4.2: the cutoff `C_i` and the features `Φ_{i,p}` are smooth
functions of the point, and the field `H_i(x) = ⟨Ξ, Φ_i(x)⟩` is a linear function of the
coefficients with `⟨grad H_i(y), v⟩ = ⟨Ξ, D_v Φ_i(y)⟩` (Lemma 4.3).

The feature is smooth on the open set where the blocks `x_i, …, x_h` are nonzero, as a product of
smooth functions, and vanishes identically near a point with a zero block, because `χ = 0` on
`[0, 0.65]`.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

/-! ## The fixed smooth functions -/

lemma bumpRho_eq : bumpRho = expNegInvGlue := by
  funext t
  unfold bumpRho expNegInvGlue
  by_cases h : 0 < t
  · rw [if_pos h, if_neg (not_le.2 h)]
    congr 1
    rw [neg_div, one_div]
  · rw [if_neg h, if_pos (not_lt.1 h)]

lemma contDiff_bumpRho : ContDiff ℝ ∞ bumpRho := by
  rw [bumpRho_eq]
  exact expNegInvGlue.contDiff

lemma contDiff_Gcut : ContDiff ℝ ∞ Gcut := by
  have h : Gcut = fun a => bumpRho a / (bumpRho a + bumpRho (1 / 20 - a)) := rfl
  rw [h]
  refine ContDiff.div contDiff_bumpRho
    (contDiff_bumpRho.add (contDiff_bumpRho.comp (contDiff_const.sub contDiff_id))) fun a => ?_
  by_cases ha : 0 < a
  · exact (add_pos_of_pos_of_nonneg (bumpRho_pos ha) (bumpRho_nonneg _)).ne'
  · exact (add_pos_of_nonneg_of_pos (bumpRho_nonneg _)
      (bumpRho_pos (by linarith [not_lt.1 ha]))).ne'

lemma contDiff_chiCut : ContDiff ℝ ∞ chiCut := by
  have h : chiCut = fun r => Gcut (r - 0.65) * Gcut (1 - r) := funext chiCut_eq
  rw [h]
  exact (contDiff_Gcut.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_Gcut.comp (contDiff_const.sub contDiff_id))

variable {n : ℕ}

/-! ## Blocks, the cutoff and the directions -/

/-- `x ↦ x_l` as a continuous linear map. -/
noncomputable def blkL (l : Lvl n) : Point (dn n) →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => blk x l
      map_add' := fun x y => by
        ext a
        show (x + y) (finProdFinEquiv (l, a)) =
          x (finProdFinEquiv (l, a)) + y (finProdFinEquiv (l, a))
        rfl
      map_smul' := fun r x => by
        ext a
        show (r • x) (finProdFinEquiv (l, a)) = r * x (finProdFinEquiv (l, a))
        rfl }

lemma blkL_apply (l : Lvl n) (x : Point (dn n)) : blkL l x = blk x l := rfl

lemma contDiff_blk (l : Lvl n) : ContDiff ℝ ∞ fun x : Point (dn n) => blk x l :=
  (blkL l).contDiff

/-- Near a point with a zero block the cutoff of that block vanishes. -/
lemma eventually_chiCut_blk_eq_zero {x : Point (dn n)} {l : Lvl n} (h : blk x l = 0) :
    ∀ᶠ x' in nhds x, chiCut (‖blk x' l‖ / Real.sqrt n) = 0 := by
  by_cases hn : n = 0
  · subst hn
    refine Filter.Eventually.of_forall fun x' => ?_
    rw [Nat.cast_zero, Real.sqrt_zero, div_zero]
    exact chiCut_of_le (by norm_num)
  · have hnpos : (0 : ℝ) < Real.sqrt n :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hmem : Metric.ball x (0.65 * Real.sqrt n) ∈ nhds x :=
      Metric.ball_mem_nhds x (by positivity)
    filter_upwards [hmem] with x' hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have h1 := norm_blk_sub_le x x' l
    rw [h, sub_zero] at h1
    refine chiCut_of_le ?_
    rw [div_le_iff₀ hnpos]
    linarith

lemma contDiff_chiCut_blk (l : Lvl n) :
    ContDiff ℝ ∞ fun x : Point (dn n) => chiCut (‖blk x l‖ / Real.sqrt n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : blk x l = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_chiCut_blk_eq_zero h)
  · exact contDiff_chiCut.contDiffAt.comp x
      ((((contDiff_blk l).contDiffAt).norm ℝ h).div_const _)

/-- The cutoff `C_j` is smooth. -/
theorem contDiff_Ccut (j : Lvl n) : ContDiff ℝ ∞ (Ccut j) := by
  have h : Ccut j = fun x : Point (dn n) => ∏ l ∈ Finset.univ.filter (fun l : Lvl n => j ≤ l),
      chiCut (‖blk x l‖ / Real.sqrt n) := rfl
  rw [h]
  exact contDiff_prod fun l _ => contDiff_chiCut_blk l

/-- Near a point with a zero block of level `≥ j` the cutoff `C_j` vanishes. -/
lemma eventually_Ccut_eq_zero {j : Lvl n} {x : Point (dn n)} {l : Lvl n} (hl : j ≤ l)
    (h : blk x l = 0) : ∀ᶠ x' in nhds x, Ccut j x' = 0 := by
  filter_upwards [eventually_chiCut_blk_eq_zero h] with x' hx'
  exact le_antisymm ((Ccut_le_factor j x' hl).trans hx'.le) (Ccut_nonneg j x')

lemma contDiffAt_dir {x : Point (dn n)} {l : Lvl n} (h : blk x l ≠ 0) :
    ContDiffAt ℝ ∞ (fun x' : Point (dn n) => dir x' l) x := by
  have hb : ContDiffAt ℝ ∞ (fun x' : Point (dn n) => blk x' l) x := (contDiff_blk l).contDiffAt
  exact ((hb.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul hb

/-! ## The features -/

/-- **Lemma 4.1 for the features.** `Φ_{i,p}` is smooth. -/
theorem contDiff_feat (i : Lvl n) (p : Deg n) : ContDiff ℝ ∞ (feat i p) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ∀ l : Lvl n, i ≤ l → blk x l ≠ 0
  · rw [contDiffAt_euclidean]
    rintro ⟨⟨j', p'⟩, ι⟩
    by_cases hb : (j', p') = (i, p)
    · have hc : (fun x' : Point (dn n) => feat i p x' ⟨(j', p'), ι⟩) = fun x' =>
          Real.sqrt n * aa n j' p' * Ccut j' x' *
            ∏ m : Fin (p'.1 * S n j'), extendDirs (dir x')
              ((j' : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j')) (ι m) := by
        funext x'
        show (if (j', p') = (i, p) then _ else _) = _
        rw [if_pos hb]
        rfl
      rw [hc]
      have hji : j' = i := (Prod.ext_iff.1 hb).1
      refine (contDiffAt_const.mul (contDiff_Ccut j').contDiffAt).mul
        (contDiffAt_prod fun m _ => ?_)
      have hL : lvl j' p' m < hh n + 1 := Nat.lt_succ_of_le (lvl_le j' p' m)
      have hf : (fun x' : Point (dn n) => extendDirs (dir x')
          ((j' : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j')) (ι m)) =
          fun x' => dir x' ⟨lvl j' p' m, hL⟩ (ι m) := by
        funext x'
        unfold extendDirs
        rw [dif_pos (show (j' : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j') < hh n + 1 from hL)]
        rfl
      rw [hf]
      have hle : i ≤ (⟨lvl j' p' m, hL⟩ : Lvl n) := by
        rw [← hji]
        exact le_lvl j' p' m
      exact contDiffAt_euclidean.1 (contDiffAt_dir (hx _ hle)) (ι m)
    · have hc : (fun x' : Point (dn n) => feat i p x' ⟨(j', p'), ι⟩) = fun _ => 0 := by
        funext x'
        show (if (j', p') = (i, p) then _ else _) = _
        rw [if_neg hb]
      rw [hc]
      exact contDiffAt_const
  · obtain ⟨l, hl'⟩ := not_forall.1 hx
    obtain ⟨hl, h0'⟩ := Classical.not_imp.1 hl'
    have h0 : blk x l = 0 := not_not.1 h0'
    have hev : feat i p =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [eventually_Ccut_eq_zero hl h0] with x' hx'
      exact (feat_zero_of_Ccut i p hx').1
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma differentiable_feat (i : Lvl n) (p : Deg n) : Differentiable ℝ (feat i p) :=
  (contDiff_feat i p).differentiable (by simp)

theorem contDiff_featLevel (i : Lvl n) : ContDiff ℝ ∞ (featLevel i) := by
  have h : featLevel i = fun x : Point (dn n) => ∑ p : Deg n, feat i p x := rfl
  rw [h]
  exact ContDiff.sum fun p _ => contDiff_feat i p

lemma differentiable_featLevel (i : Lvl n) : Differentiable ℝ (featLevel i) :=
  (contDiff_featLevel i).differentiable (by simp)

lemma fderiv_featLevel (i : Lvl n) (y v : Point (dn n)) :
    fderiv ℝ (featLevel i) y v = ∑ p : Deg n, fderiv ℝ (feat i p) y v := by
  have h : featLevel i = fun x : Point (dn n) => ∑ p : Deg n, feat i p x := rfl
  rw [h, fderiv_fun_sum fun p _ => (differentiable_feat i p) y]
  simp

/-! ## The field -/

/-- **Lemma 4.3.** The field of level `i` is differentiable in the point, with
`⟨grad H_i(y), v⟩ = ⟨Ξ, D_v Φ_i(y)⟩`. -/
theorem inner_gradient_field (Ξ : Coef n) (i : Lvl n) (y v : Point (dn n)) :
    ⟪gradient (field Ξ i) y, v⟫ = ⟪Ξ, fderiv ℝ (featLevel i) y v⟫ := by
  have hΦ : HasFDerivAt (featLevel i) (fderiv ℝ (featLevel i) y) y :=
    (differentiable_featLevel i y).hasFDerivAt
  have hf : HasFDerivAt (field Ξ i) ((innerSL ℝ Ξ).comp (fderiv ℝ (featLevel i) y)) y :=
    (innerSL ℝ Ξ).hasFDerivAt.comp y hΦ
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply, hf.fderiv]
  rfl

lemma differentiable_field (Ξ : Coef n) (i : Lvl n) : Differentiable ℝ (field Ξ i) := fun y =>
  ((innerSL ℝ Ξ).hasFDerivAt.comp y
    (differentiable_featLevel i y).hasFDerivAt).differentiableAt

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Family.Tangent ====================

section

/-!
# Derivatives of the features along tangential directions

Zhou, Suzuki, arXiv:2611.05813, §5.1.2 (pp. 36–38). A direction `v` is tangential at `y` when
every block of `v` is orthogonal to the corresponding block of `y`.

* `fderiv_Ccut_tangential`: the cutoff has zero derivative along tangential directions.
* `inner_feat_fderiv_tangential` (equation (38)): for tangential `v`,
  `⟨Φ_{i,p}(X), D_v Φ_{i,p}(y)⟩ = n a_{i,p}² · p T_i(X, y)^{p−1} · C_i(X) C_i(y) D_v[T_i(X, ·)](y)`;
  the last three factors do not depend on the degree `p`.
* `inner_featLevel_fderiv_eq_zero`, `inner_fderiv_fderiv_eq_zero` (Fact 6): if `v` lives in block
  `k` and is orthogonal to `y_k` and `z_k`, then `D_v Φ_i(y) ⊥ Φ_i(z)`, and `D_v Φ_i(y) ⊥ D_w Φ_i(z)`
  for every `w` with `w_k ⊥ v_k`.

All three rest on the same observation: the function is even along the line `s ↦ y + s v`,
because the kernel `⟨Φ_i(y), Φ_i(z)⟩` depends only on the norms of the blocks and on the inner
products of corresponding blocks.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

/-! ## Functions that are even along a line -/

lemma hasDerivAt_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {y : E} (v : E)
    (hf : HasFDerivAt f f' y) : HasDerivAt (fun s : ℝ => f (y + s • v)) (f' v) 0 := by
  have hline : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    simpa using h
  have hy : HasFDerivAt f f' ((fun s : ℝ => y + s • v) 0) := by simpa using hf
  exact hy.comp_hasDerivAt (0 : ℝ) hline

/-- A function that is even along the line through `y` in the direction `v` has zero derivative
along `v` at `y`. -/
lemma fderiv_eq_zero_of_even_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {y v : E}
    (hf : DifferentiableAt ℝ f y) (heven : ∀ s : ℝ, f (y + s • v) = f (y - s • v)) :
    fderiv ℝ f y v = 0 := by
  have h1 := hasDerivAt_line v hf.hasFDerivAt
  have h2 : HasDerivAt ((fun s : ℝ => f (y + s • v)) ∘ Neg.neg) ((-1 : ℝ) • fderiv ℝ f y v) 0 :=
    HasDerivAt.scomp (0 : ℝ) (by simpa using h1) (hasDerivAt_neg 0)
  have hfun : ((fun s : ℝ => f (y + s • v)) ∘ Neg.neg) = fun s : ℝ => f (y + s • v) := by
    funext s
    show f (y + (-s) • v) = f (y + s • v)
    rw [heven s, neg_smul, sub_eq_add_neg]
  rw [hfun] at h2
  have h3 := h1.unique h2
  have h4 : (2 : ℝ) • fderiv ℝ f y v = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h3]
    simp
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

lemma norm_add_smul_eq_norm_sub_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {a b : F} (h : ⟪a, b⟫ = 0) (s : ℝ) : ‖a + s • b‖ = ‖a - s • b‖ := by
  have h1 : ‖a + s • b‖ ^ 2 = ‖a - s • b‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, h]
    ring
  exact le_antisymm (le_of_sq_le_sq h1.le (norm_nonneg _)) (le_of_sq_le_sq h1.ge (norm_nonneg _))

variable {n : ℕ}

lemma blk_add_smul (y v : Point (dn n)) (s : ℝ) (l : Lvl n) :
    blk (y + s • v) l = blk y l + s • blk v l := by
  rw [← blkL_apply, map_add, map_smul]
  rfl

lemma blk_sub_smul (y v : Point (dn n)) (s : ℝ) (l : Lvl n) :
    blk (y - s • v) l = blk y l - s • blk v l := by
  rw [← blkL_apply, map_sub, map_smul]
  rfl

/-! ## The kernel depends only on norms and inner products of blocks -/

lemma Ccut_congr (i : Lvl n) {y y' : Point (dn n)} (h : ∀ l, ‖blk y l‖ = ‖blk y' l‖) :
    Ccut i y = Ccut i y' := by
  unfold Ccut
  exact Finset.prod_congr rfl fun l _ => by rw [h l]

lemma Tcorr_congr_right (i : Lvl n) (X : Point (dn n)) {y y' : Point (dn n)}
    (hn : ∀ l, ‖blk y l‖ = ‖blk y' l‖) (hi : ∀ l, ⟪blk X l, blk y l⟫ = ⟪blk X l, blk y' l⟫) :
    Tcorr i X y = Tcorr i X y' := by
  unfold Tcorr
  exact Finset.prod_congr rfl fun l _ => by rw [hn l, hi l]

lemma inner_featLevel (i : Lvl n) (y z : Point (dn n)) :
    ⟪featLevel i y, featLevel i z⟫ =
      ∑ p : Deg n, n * aa n i p ^ 2 * Ccut i y * Ccut i z * Tcorr i y z ^ p.1 := by
  unfold featLevel
  rw [sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_sum, Finset.sum_eq_single p
    (fun p' _ hp' => inner_feat_ne (fun e => hp' (Prod.ext_iff.1 e).2) y z)
    (fun h => absurd (Finset.mem_univ _) h), inner_feat]

lemma inner_featLevel_congr_right (i : Lvl n) (X : Point (dn n)) {y y' : Point (dn n)}
    (hn : ∀ l, ‖blk y l‖ = ‖blk y' l‖) (hi : ∀ l, ⟪blk X l, blk y l⟫ = ⟪blk X l, blk y' l⟫) :
    ⟪featLevel i X, featLevel i y⟫ = ⟪featLevel i X, featLevel i y'⟫ := by
  rw [inner_featLevel, inner_featLevel, Ccut_congr i hn, Tcorr_congr_right i X hn hi]

/-! ## The cutoff along tangential directions -/

/-- The cutoff has zero derivative along a tangential direction. -/
theorem fderiv_Ccut_tangential (i : Lvl n) {y v : Point (dn n)}
    (hv : ∀ l, ⟪blk y l, blk v l⟫ = 0) : fderiv ℝ (Ccut i) y v = 0 := by
  refine fderiv_eq_zero_of_even_line ((contDiff_Ccut i).differentiable (by simp) y) fun s => ?_
  refine Ccut_congr i fun l => ?_
  rw [blk_add_smul, blk_sub_smul]
  exact norm_add_smul_eq_norm_sub_smul (hv l) s

/-! ## Equation (38) -/

lemma differentiableAt_Tcorr_right (i : Lvl n) (X : Point (dn n)) {y : Point (dn n)}
    (hy : ∀ l : Lvl n, i ≤ l → blk y l ≠ 0) :
    DifferentiableAt ℝ (fun y' : Point (dn n) => Tcorr i X y') y := by
  have h : ContDiffAt ℝ ∞ (fun y' : Point (dn n) => Tcorr i X y') y := by
    have e : (fun y' : Point (dn n) => Tcorr i X y') = fun y' =>
        ∏ k ∈ Finset.univ.filter (fun k : Lvl n => i ≤ k),
          (⟪blk X k, blk y' k⟫ / (‖blk X k‖ * ‖blk y' k‖)) ^ (KK n ^ ((k : ℕ) - i)) := rfl
    rw [e]
    refine contDiffAt_prod fun k hk => ?_
    have hik : i ≤ k := (Finset.mem_filter.1 hk).2
    by_cases hX : blk X k = 0
    · have e2 : (fun y' : Point (dn n) =>
          (⟪blk X k, blk y' k⟫ / (‖blk X k‖ * ‖blk y' k‖)) ^ (KK n ^ ((k : ℕ) - i))) =
          fun _ => (0 : ℝ) ^ (KK n ^ ((k : ℕ) - i)) := by
        funext y'
        rw [hX, inner_zero_left, zero_div]
      rw [e2]
      exact contDiffAt_const
    · have hb : ContDiffAt ℝ ∞ (fun y' : Point (dn n) => blk y' k) y :=
        (contDiff_blk k).contDiffAt
      refine ContDiffAt.pow ?_ _
      refine (contDiffAt_const.inner ℝ hb).div (contDiffAt_const.mul (hb.norm ℝ (hy k hik))) ?_
      exact mul_ne_zero (norm_ne_zero_iff.2 hX) (norm_ne_zero_iff.2 (hy k hik))
  exact h.differentiableAt (by simp)

/-- **Equation (38).** The inner product of the feature at `X` with a tangential derivative of
the feature at `y`. -/
theorem inner_feat_fderiv_tangential (i : Lvl n) (p : Deg n) (X : Point (dn n))
    {y v : Point (dn n)} (hv : ∀ l, ⟪blk y l, blk v l⟫ = 0) :
    ⟪feat i p X, fderiv ℝ (feat i p) y v⟫ =
      n * aa n i p ^ 2 * p.1 * Tcorr i X y ^ (p.1 - 1) *
        (Ccut i X * Ccut i y * fderiv ℝ (fun y' : Point (dn n) => Tcorr i X y') y v) := by
  by_cases hC : Ccut i y = 0
  · rw [(feat_zero_of_Ccut i p hC).2 v, inner_zero_right, hC]
    ring
  have hyb : ∀ l : Lvl n, i ≤ l → blk y l ≠ 0 := fun l hl => blk_ne_zero_of_Ccut_ne hC hl
  have hT := (differentiableAt_Tcorr_right i X hyb).hasFDerivAt
  have hCd := ((contDiff_Ccut i).differentiable (by simp) y).hasFDerivAt
  have hF : HasFDerivAt (fun y' : Point (dn n) => ⟪feat i p X, feat i p y'⟫)
      ((innerSL ℝ (feat i p X)).comp (fderiv ℝ (feat i p) y)) y :=
    (innerSL ℝ (feat i p X)).hasFDerivAt.comp y (differentiable_feat i p y).hasFDerivAt
  have h1 := hasDerivAt_line v hF
  have hC1 := hasDerivAt_line v hCd
  rw [fderiv_Ccut_tangential i hv] at hC1
  have hT1 := hasDerivAt_line v hT
  have h2 := (((hC1.mul (hT1.pow p.1)).const_mul ((n : ℝ) * aa n i p ^ 2 * Ccut i X)))
  have hfun : (fun s : ℝ => ⟪feat i p X, feat i p (y + s • v)⟫) = fun s : ℝ =>
      (n : ℝ) * aa n i p ^ 2 * Ccut i X *
        (Ccut i (y + s • v) * ((fun s : ℝ => Tcorr i X (y + s • v)) ^ p.1) s) := by
    funext s
    rw [inner_feat, Pi.pow_apply]
    ring
  rw [hfun] at h1
  have h3 := h1.unique h2
  have h4 : ((innerSL ℝ (feat i p X)).comp (fderiv ℝ (feat i p) y)) v =
      ⟪feat i p X, fderiv ℝ (feat i p) y v⟫ := rfl
  rw [← h4, h3]
  simp only [zero_smul, add_zero, zero_mul, zero_add]
  ring

/-! ## Fact 6 -/

/-- If `v` lives in block `k` and is orthogonal to `y_k` and `z_k`, then `D_v Φ_i(y) ⊥ Φ_i(z)`. -/
theorem inner_featLevel_fderiv_eq_zero (i k : Lvl n) {y v z : Point (dn n)}
    (hsupp : ∀ l, l ≠ k → blk v l = 0) (hy : ⟪blk y k, blk v k⟫ = 0)
    (hz : ⟪blk z k, blk v k⟫ = 0) :
    ⟪featLevel i z, fderiv ℝ (featLevel i) y v⟫ = 0 := by
  have hF : HasFDerivAt (fun y' : Point (dn n) => ⟪featLevel i z, featLevel i y'⟫)
      ((innerSL ℝ (featLevel i z)).comp (fderiv ℝ (featLevel i) y)) y :=
    (innerSL ℝ (featLevel i z)).hasFDerivAt.comp y (differentiable_featLevel i y).hasFDerivAt
  have h0 := fderiv_eq_zero_of_even_line (v := v) hF.differentiableAt fun s => ?_
  · rw [hF.fderiv] at h0
    exact h0
  refine inner_featLevel_congr_right i z (fun l => ?_) (fun l => ?_)
  · rw [blk_add_smul, blk_sub_smul]
    by_cases hl : l = k
    · rw [hl]
      exact norm_add_smul_eq_norm_sub_smul hy s
    · rw [hsupp l hl, smul_zero, add_zero, sub_zero]
  · rw [blk_add_smul, blk_sub_smul, inner_add_right, inner_sub_right, real_inner_smul_right]
    by_cases hl : l = k
    · rw [hl, hz]
      ring
    · rw [hsupp l hl, inner_zero_right]
      ring

/-- If moreover `w_k ⊥ v_k`, then `D_v Φ_i(y) ⊥ D_w Φ_i(z)`. -/
theorem inner_fderiv_fderiv_eq_zero (i k : Lvl n) {y v z w : Point (dn n)}
    (hsupp : ∀ l, l ≠ k → blk v l = 0) (hy : ⟪blk y k, blk v k⟫ = 0)
    (hz : ⟪blk z k, blk v k⟫ = 0) (hw : ⟪blk w k, blk v k⟫ = 0) :
    ⟪fderiv ℝ (featLevel i) z w, fderiv ℝ (featLevel i) y v⟫ = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : Coef n, c = fderiv ℝ (featLevel i) y v := ⟨_, rfl⟩
  rw [← hc]
  have hF : HasFDerivAt (fun z' : Point (dn n) => ⟪featLevel i z', c⟫)
      ((innerSL ℝ c).comp (fderiv ℝ (featLevel i) z)) z := by
    have h := (innerSL ℝ c).hasFDerivAt.comp z (differentiable_featLevel i z).hasFDerivAt
    have e : (fun z' : Point (dn n) => ⟪featLevel i z', c⟫) = ⇑(innerSL ℝ c) ∘ featLevel i := by
      funext z'
      exact real_inner_comm _ _
    rw [e]
    exact h
  have h1 := hasDerivAt_line w hF
  have hzero : (fun s : ℝ => ⟪featLevel i (z + s • w), c⟫) = fun _ => 0 := by
    funext s
    rw [hc]
    refine inner_featLevel_fderiv_eq_zero i k hsupp hy ?_
    rw [blk_add_smul, inner_add_left, real_inner_smul_left, hz, hw]
    ring
  rw [hzero] at h1
  have h2 := h1.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have h3 : ((innerSL ℝ c).comp (fderiv ℝ (featLevel i) z)) w =
      ⟪c, fderiv ℝ (featLevel i) z w⟫ := rfl
  rw [real_inner_comm, ← h3, h2]

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Energy.Geom ====================

section

/-!
# Blocks of a direction, and the reply of the field oracle as a function of the coefficients

Preparations for Theorem 6 of Zhou, Suzuki, arXiv:2611.05813 (§5.1, pp. 34–38).

* `emb k` embeds `ℝ^n` as block `k` of `ℝ^{d_n}`; every direction is the sum of its blocks.
* The features of level `i` depend only on the blocks `≥ i` (`feat_congr`), so their derivatives
  along the blocks `< i` vanish (`fderiv_featLevel_emb_lower`).
* `replyOf i π y` is the first-order reply `(H_i(y), grad H_i(y))` of the field with coefficient vector
  `π`. It is linear in `π` through the representers `Φ_i(y)` and `D_v Φ_i(y)` (Lemma 4.3), so it is
  unchanged by adding a vector orthogonal to all of them (`replyOf_add`).
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## Blocks -/

lemma ext_blk {x y : Point (dn n)} (h : ∀ l, blk x l = blk y l) : x = y := by
  ext idx
  have h3 : finProdFinEquiv ((finProdFinEquiv (m := hh n + 1) (n := n)).symm idx) = idx :=
    Equiv.apply_symm_apply _ _
  have hb : ∀ z : Point (dn n),
      blk z ((finProdFinEquiv (m := hh n + 1) (n := n)).symm idx).1
        ((finProdFinEquiv (m := hh n + 1) (n := n)).symm idx).2 = z idx := by
    intro z
    rw [blk_apply]
    show z (finProdFinEquiv ((finProdFinEquiv (m := hh n + 1) (n := n)).symm idx)) = z idx
    rw [h3]
  rw [← hb x, ← hb y, h]

/-- The embedding of `ℝ^n` as block `k`. -/
noncomputable def emb (k : Lvl n) : Point n →L[ℝ] Point (dn n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun idx : Fin (dn n) =>
        if ((finProdFinEquiv (m := hh n + 1) (n := n)).symm idx).1 = k then
          u ((finProdFinEquiv (m := hh n + 1) (n := n)).symm idx).2 else 0
      map_add' := fun u v => by
        ext idx
        show (if _ then (u + v) _ else 0) = (if _ then u _ else 0) + (if _ then v _ else 0)
        split_ifs
        · rfl
        · simp
      map_smul' := fun r u => by
        ext idx
        show (if _ then (r • u) _ else 0) = r * (if _ then u _ else 0)
        split_ifs
        · rfl
        · simp }

lemma blk_emb (k l : Lvl n) (u : Point n) : blk (emb k u) l = if l = k then u else 0 := by
  ext a
  rw [blk_apply]
  show (if ((finProdFinEquiv (m := hh n + 1) (n := n)).symm (finProdFinEquiv (l, a))).1 = k then
    u ((finProdFinEquiv (m := hh n + 1) (n := n)).symm (finProdFinEquiv (l, a))).2 else 0) = _
  rw [Equiv.symm_apply_apply]
  split_ifs <;> rfl

lemma blk_emb_self (k : Lvl n) (u : Point n) : blk (emb k u) k = u := by
  rw [blk_emb, if_pos rfl]

lemma blk_emb_ne {k l : Lvl n} (h : l ≠ k) (u : Point n) : blk (emb k u) l = 0 := by
  rw [blk_emb, if_neg h]

/-- A direction is the sum of its blocks. -/
lemma sum_emb_blk (x : Point (dn n)) : ∑ k : Lvl n, emb k (blk x k) = x := by
  refine ext_blk fun l => ?_
  rw [← blkL_apply, map_sum]
  simp_rw [blkL_apply, blk_emb]
  rw [Finset.sum_ite_eq]
  simp

/-! ## The features depend only on the blocks `≥ i` -/

lemma ext_blockProj {X Y : Coef n} (h : ∀ j p, blockProj j p X = blockProj j p Y) : X = Y := by
  ext ⟨⟨j, p⟩, ι⟩
  have h1 := congrArg (fun T : Ten (Fin (p.1 * S n j)) n => T ι) (h j p)
  exact h1

lemma uvec_congr {x x' : Point (dn n)} {L : ℕ}
    (h : ∀ hL : L < hh n + 1, blk x ⟨L, hL⟩ = blk x' ⟨L, hL⟩) : uvec x L = uvec x' L := by
  funext c
  by_cases hL : L < hh n + 1
  · rw [uvec_of_lt x hL, uvec_of_lt x' hL]
    unfold dir
    rw [h hL]
  · unfold uvec extendDirs
    rw [dif_neg hL, dif_neg hL]

lemma feat_congr (i : Lvl n) (p : Deg n) {x x' : Point (dn n)}
    (h : ∀ l : Lvl n, i ≤ l → blk x l = blk x' l) : feat i p x = feat i p x' := by
  refine ext_blockProj fun j p' => ?_
  by_cases hb : (j, p') = (i, p)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hb
    rw [blockProj_feat_self, blockProj_feat_self]
    have hC : Ccut j x = Ccut j x' := by
      unfold Ccut
      exact Finset.prod_congr rfl fun l hl => by rw [h l (Finset.mem_filter.1 hl).2]
    have hv : vfield j p' x = vfield j p' x' := by
      funext m
      exact uvec_congr fun hL => h ⟨lvl j p' m, hL⟩ (le_lvl j p' m)
    rw [hC, hv]
  · rw [blockProj_feat_ne hb, blockProj_feat_ne hb]

/-- The derivative of a feature of level `i` along a block below `i` vanishes. -/
lemma fderiv_feat_emb_lower (i : Lvl n) (p : Deg n) {k : Lvl n} (hk : k < i)
    (y : Point (dn n)) (u : Point n) : fderiv ℝ (feat i p) y (emb k u) = 0 := by
  refine fderiv_eq_zero_of_even_line (differentiable_feat i p y) fun s => ?_
  refine feat_congr i p fun l hl => ?_
  have hlk : l ≠ k := fun e => absurd (e ▸ hl) (not_le.2 hk)
  rw [blk_add_smul, blk_sub_smul, blk_emb_ne hlk, smul_zero, add_zero, sub_zero]

lemma fderiv_featLevel_emb_lower (i : Lvl n) {k : Lvl n} (hk : k < i) (y : Point (dn n))
    (u : Point n) : fderiv ℝ (featLevel i) y (emb k u) = 0 := by
  rw [fderiv_featLevel]
  exact Finset.sum_eq_zero fun p _ => fderiv_feat_emb_lower i p hk y u

/-! ## The reply of the field oracle -/

/-- The first-order reply `(H_i(y), grad H_i(y))` of the field with coefficient vector `π`. -/
noncomputable def replyOf (i : Lvl n) (π : Coef n) (y : Point (dn n)) : ℝ × Point (dn n) :=
  (field π i y, gradient (field π i) y)

/-- Adding a vector orthogonal to the representers of the query does not change the reply. -/
lemma replyOf_add (i : Lvl n) (π η : Coef n) (y : Point (dn n))
    (h0 : ⟪η, featLevel i y⟫ = 0) (h1 : ∀ v, ⟪η, fderiv ℝ (featLevel i) y v⟫ = 0) :
    replyOf i (π + η) y = replyOf i π y := by
  unfold replyOf
  refine Prod.ext ?_ ?_
  · show field (π + η) i y = field π i y
    unfold field
    rw [inner_add_left, h0, add_zero]
  · show gradient (field (π + η) i) y = gradient (field π i) y
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_field, inner_gradient_field, inner_add_left, h1 v, add_zero]

lemma continuous_featLevel (i : Lvl n) : Continuous (featLevel i) :=
  (contDiff_featLevel i).continuous

lemma continuous_fderiv_featLevel (i : Lvl n) : Continuous fun y => fderiv ℝ (featLevel i) y :=
  (contDiff_featLevel i).continuous_fderiv (by simp)

/-- The reply is jointly continuous in the coefficients and the query. -/
lemma continuous_replyOf (i : Lvl n) :
    Continuous fun p : Coef n × Point (dn n) => replyOf i p.1 p.2 := by
  unfold replyOf
  refine Continuous.prodMk ?_ ?_
  · exact continuous_fst.inner ((continuous_featLevel i).comp continuous_snd)
  · have hg : ∀ p : Coef n × Point (dn n), gradient (field p.1 i) p.2 =
        (InnerProductSpace.toDual ℝ (Point (dn n))).symm
          ((innerSL ℝ p.1).comp (fderiv ℝ (featLevel i) p.2)) := by
      intro p
      have hf : HasFDerivAt (field p.1 i)
          ((innerSL ℝ p.1).comp (fderiv ℝ (featLevel i) p.2)) p.2 :=
        (innerSL ℝ p.1).hasFDerivAt.comp p.2 (differentiable_featLevel i p.2).hasFDerivAt
      unfold gradient
      rw [hf.fderiv]
    simp_rw [hg]
    refine (InnerProductSpace.toDual ℝ (Point (dn n))).symm.continuous.comp ?_
    exact ((innerSL ℝ (E := Coef n)).continuous.comp continuous_fst).clm_comp
      ((continuous_fderiv_featLevel i).comp continuous_snd)

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Gauss.Split ====================

section

/-!
# Splitting off one coordinate of a standard Gaussian

For a unit vector `e` of a finite-dimensional Euclidean space `E` and `G ∼ N(0, I_E)`, the
coordinate `⟨e, G⟩` is `N(0, 1)` and independent of the rest `G − ⟨e, G⟩ e`. This is the one-step
form of the Gaussian conditioning lemma (Zhou, Suzuki, arXiv:2611.05813, Lemma 3.4, p. 17).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma cov_inner_stdGaussian (x y : E) :
    cov[fun u : E => ⟪x, u⟫, fun u : E => ⟪y, u⟫; stdGaussian E] = ⟪x, y⟫ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply]

/-- The coordinate along a unit vector and the orthogonal remainder, as one linear map. -/
noncomputable def splitMap (e : E) : E →L[ℝ] ℝ × E :=
  (innerSL ℝ e).prod (ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma splitMap_apply (e G : E) : splitMap e G = (⟪e, G⟫, G - ⟪e, G⟫ • e) := by
  simp [splitMap, innerSL_apply_apply]

theorem stdGaussian_split (e : E) (he : ‖e‖ = 1) :
    (stdGaussian E).map (fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e)) =
      (gaussianReal 0 1).prod ((stdGaussian E).map (fun G : E => G - ⟪e, G⟫ • e)) := by
  have hpair : HasGaussianLaw (fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e)) (stdGaussian E) := by
    have h := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun (splitMap e)
    simpa using h
  have hind : IndepFun (fun G : E => ⟪e, G⟫) (fun G : E => G - ⟪e, G⟫ • e) (stdGaussian E) := by
    refine hpair.indepFun_of_covariance_inner fun x y => ?_
    have h1 : (fun G : E => ⟪x, ⟪e, G⟫⟫) = fun G : E => ⟪x • e, G⟫ := by
      funext G
      rw [real_inner_smul_left]
      simp [mul_comm]
    have h2 : (fun G : E => ⟪y, G - ⟪e, G⟫ • e⟫) = fun G : E => ⟪y - ⟪y, e⟫ • e, G⟫ := by
      funext G
      rw [inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left]
      ring
    rw [h1, h2, cov_inner_stdGaussian, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      real_inner_comm e y]
    ring
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hind
  have hX1 : (stdGaussian E).map (fun G : E => ⟪e, G⟫) = gaussianReal 0 1 := by
    have hfun : (fun G : E => ⟪e, G⟫) = ⇑(innerSL ℝ e) := by
      funext G; rw [innerSL_apply_apply]
    have hgl : HasGaussianLaw (⇑(innerSL ℝ e)) (stdGaussian E) := by
      rw [← hfun]; exact hpair.fst
    rw [hfun, hgl.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, he]
    simp
  rw [hmap, hX1]

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.Run ====================

section

/-!
# The measurement record, one scalar at a time

Zhou, Suzuki, arXiv:2611.05813, §3.1 and the setup of the proof of Theorem 3 (p. 19): the entries
of a `q`-round record are listed in order (round by round) and filled in one at a time. Because the
batch and the label of round `k` depend only on the rounds before `k`, the sequential run
`run … (allIdx q m) 0` is the record `MeasProcess.record` of the platform definition, which is
defined as the `q`-th iterate of one synchronous round of measurements.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Gauss

open SampQueryLB.WarmSLC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {O : Type*} [MeasurableSpace O] {q : ℕ} {m : Fin q → ℕ}

/-- The index of a scalar measurement: round `k`, position `b` in the batch. -/
abbrev Idx (q : ℕ) (m : Fin q → ℕ) := Σ k : Fin q, Fin (m k)

/-- All indices, round by round. -/
def allIdx (q : ℕ) (m : Fin q → ℕ) : List (Idx q m) :=
  (List.finRange q).flatMap fun k => (List.finRange (m k)).map fun b => (⟨k, b⟩ : Idx q m)

/-- A record with one entry replaced. -/
def upd (z : Rec q m) (i : Idx q m) (x : ℝ) : Rec q m :=
  Function.update z i.1 (Function.update (z i.1) i.2 x)

lemma upd_self (z : Rec q m) (i : Idx q m) (x : ℝ) : upd z i x i.1 i.2 = x := by
  simp [upd]

lemma upd_row_of_ne (z : Rec q m) (i : Idx q m) (x : ℝ) {k : Fin q} (h : k ≠ i.1) :
    upd z i x k = z k := by
  simp [upd, Function.update_of_ne h]

lemma upd_of_ne (z : Rec q m) (i j : Idx q m) (x : ℝ) (h : j ≠ i) :
    upd z i x j.1 j.2 = z j.1 j.2 := by
  obtain ⟨k, b⟩ := j
  obtain ⟨k', b'⟩ := i
  by_cases hk : k = k'
  · subst hk
    have hb : b ≠ b' := fun hb => h (by rw [hb])
    simp [upd, Function.update_of_ne hb]
  · simp [upd, Function.update_of_ne hk]

/-- The value measured at index `i` along the record `z`. -/
def entry (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) (z : Rec q m) (i : Idx q m) : ℝ :=
  if P.label i.1 (ω, z) then ⟪ξl, P.batch i.1 (ω, z) i.2⟫ else ⟪ξf, P.batch i.1 (ω, z) i.2⟫

lemma step_eq_entry (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) (z : Rec q m)
    (k : Fin q) (b : Fin (m k)) :
    P.step ω ξl ξf z k b = entry P ω ξl ξf z ⟨k, b⟩ := rfl

/-- The measured value depends only on the rounds before its own. -/
lemma entry_congr (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) {z z' : Rec q m}
    (i : Idx q m) (h : ∀ j, j < i.1 → z j = z' j) :
    entry P ω ξl ξf z i = entry P ω ξl ξf z' i := by
  unfold entry
  rw [P.label_nonanticipating i.1 ω z z' h, P.batch_nonanticipating i.1 ω z z' h]

/-- The sequential run: the entries listed in `steps` are measured in order. -/
def run (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) : List (Idx q m) → Rec q m → Rec q m
  | [], z => z
  | i :: rest, z => run P ω ξl ξf rest (upd z i (entry P ω ξl ξf z i))

lemma run_of_notMem (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) (j : Idx q m) :
    ∀ (steps : List (Idx q m)) (z : Rec q m), j ∉ steps →
      run P ω ξl ξf steps z j.1 j.2 = z j.1 j.2 := by
  intro steps
  induction steps with
  | nil => intro z _; rfl
  | cons i rest ih =>
    intro z hj
    have hji : j ≠ i := fun h => hj (by rw [h]; exact List.mem_cons_self)
    have hjr : j ∉ rest := fun h => hj (List.mem_cons_of_mem _ h)
    rw [run, ih _ hjr, upd_of_ne _ _ _ _ hji]

lemma run_row_of_lt (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) (k : Fin q) :
    ∀ (steps : List (Idx q m)) (z : Rec q m), (∀ i ∈ steps, k ≤ i.1) →
      ∀ j, j < k → run P ω ξl ξf steps z j = z j := by
  intro steps
  induction steps with
  | nil => intro z _ j _; rfl
  | cons i rest ih =>
    intro z hk j hj
    have hji : j ≠ i.1 := ne_of_lt (lt_of_lt_of_le hj (hk i List.mem_cons_self))
    rw [run, ih _ (fun i' hi' => hk i' (List.mem_cons_of_mem _ hi')) j hj,
      upd_row_of_ne _ _ _ hji]

/-- Along a list ordered by rounds and without repetition, every listed entry of the final
record is the value measured along the final record. -/
lemma run_entry (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) :
    ∀ (steps : List (Idx q m)) (z : Rec q m),
      steps.Pairwise (fun i j => i.1 ≤ j.1) → steps.Nodup → ∀ i ∈ steps,
        run P ω ξl ξf steps z i.1 i.2 = entry P ω ξl ξf (run P ω ξl ξf steps z) i := by
  intro steps
  induction steps with
  | nil => intro z _ _ i hi; simp at hi
  | cons i0 rest ih =>
    intro z hpw hnd i hi
    rw [List.pairwise_cons] at hpw
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.1 hi with rfl | hi'
    · have h1 : run P ω ξl ξf (i :: rest) z i.1 i.2 = entry P ω ξl ξf z i := by
        rw [run, run_of_notMem P ω ξl ξf i rest _ hnd.1, upd_self]
      rw [h1]
      apply entry_congr
      intro j hj
      rw [run, run_row_of_lt P ω ξl ξf i.1 rest _ hpw.1 j hj, upd_row_of_ne _ _ _ (ne_of_lt hj)]
    · rw [run]
      exact ih _ hpw.2 hnd.2 i hi'

lemma mem_allIdx (i : Idx q m) : i ∈ allIdx q m := by
  obtain ⟨k, b⟩ := i
  unfold allIdx
  rw [List.mem_flatMap]
  exact ⟨k, List.mem_finRange k, List.mem_map.2 ⟨b, List.mem_finRange b, rfl⟩⟩

lemma pairwise_allIdx : (allIdx q m).Pairwise (fun i j => i.1 ≤ j.1) := by
  unfold allIdx
  rw [List.pairwise_flatMap]
  constructor
  · intro k _
    rw [List.pairwise_map]
    exact List.pairwise_of_forall (fun _ _ => le_rfl)
  · refine (List.pairwise_lt_finRange q).imp ?_
    intro k k' hkk' x hx y hy
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b', _, rfl⟩ := List.mem_map.1 hy
    exact hkk'.le

lemma nodup_allIdx : (allIdx q m).Nodup := by
  unfold allIdx List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro k _
    exact (List.nodup_finRange (m k)).map fun b b' h => by
      have := Sigma.mk.inj h
      exact eq_of_heq this.2
  · refine (List.pairwise_lt_finRange q).imp ?_
    intro k k' hkk' x hx y hy
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b', _, rfl⟩ := List.mem_map.1 hy
    intro h
    exact (ne_of_lt hkk') (Sigma.mk.inj h).1

/-- The record of the platform definition is the sequential run over all indices. -/
theorem record_eq_run (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) :
    P.record ω ξl ξf = run P ω ξl ξf (allIdx q m) 0 := by
  set r := run P ω ξl ξf (allIdx q m) 0 with hr
  have hfix : P.step ω ξl ξf r = r := by
    funext k b
    rw [step_eq_entry, hr,
      ← run_entry P ω ξl ξf (allIdx q m) 0 pairwise_allIdx nodup_allIdx ⟨k, b⟩ (mem_allIdx _)]
  have hiter : ∀ n : ℕ, ∀ k : Fin q, (k : ℕ) < n → (P.step ω ξl ξf)^[n] 0 k = r k := by
    intro n
    induction n with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
    | succ n ih =>
      intro k hk
      rw [Function.iterate_succ_apply']
      funext b
      rw [step_eq_entry]
      have h1 : entry P ω ξl ξf ((P.step ω ξl ξf)^[n] 0) ⟨k, b⟩ = entry P ω ξl ξf r ⟨k, b⟩ :=
        entry_congr P ω ξl ξf ⟨k, b⟩ fun j hj => ih j (by
          have : (j : ℕ) < (k : ℕ) := hj
          omega)
      rw [h1, ← step_eq_entry, hfix]
  funext k
  exact hiter q k k.2

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.Seq ====================

section

/-!
# Sequential Gaussian conditioning for the shared model

Zhou, Suzuki, arXiv:2611.05813, Lemma 3.4 (Gaussian conditioning, p. 17), in the form used in the
proof of Theorem 3: when `Ξ ∼ N(0, I_E)` is measured one scalar at a time along adaptively chosen
vectors, the law of the record is an iterated integral of one-dimensional Gaussians.

The state after some measurements is a pair `(π, Q)`: `π` is the part of `Ξ` determined so far and
`Q` the orthogonal projection onto the orthogonal complement of the measured vectors, so that
`Ξ = π + Q G` with a fresh `G ∼ N(0, I_E)`. Measuring along `a` gives a value `x ∼ N(⟨π, a⟩, ‖Q a‖²)`
and the new state `(π + ((x − ⟨π, a⟩)/‖Q a‖²) Q a, Q − (Q a)(Q a)ᵀ/‖Q a‖²)`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

open SampQueryLB.WarmSLC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Orthogonal projections as continuous linear maps -/

/-- `Q` is an orthogonal projection: idempotent and symmetric. -/
structure IsOProj (Q : E →L[ℝ] E) : Prop where
  idem : ∀ x, Q (Q x) = Q x
  symm : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫

/-- Remove the direction `Q a` from the projection `Q`. -/
noncomputable def Qstep (Q : E →L[ℝ] E) (a : E) : E →L[ℝ] E :=
  Q - (‖Q a‖ ^ 2)⁻¹ • (innerSL ℝ (Q a)).smulRight (Q a)

lemma Qstep_apply (Q : E →L[ℝ] E) (a y : E) :
    Qstep Q a y = Q y - ((‖Q a‖ ^ 2)⁻¹ * ⟪Q a, y⟫) • Q a := by
  simp [Qstep, innerSL_apply_apply, smul_smul]

lemma Qstep_of_eq_zero (Q : E →L[ℝ] E) {a : E} (h : Q a = 0) : Qstep Q a = Q := by
  ext y
  rw [Qstep_apply, h, smul_zero, sub_zero]

lemma IsOProj.id : IsOProj (ContinuousLinearMap.id ℝ E) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

lemma IsOProj.step {Q : E →L[ℝ] E} (hQ : IsOProj Q) (a : E) : IsOProj (Qstep Q a) := by
  by_cases hb : Q a = 0
  · rw [Qstep_of_eq_zero Q hb]; exact hQ
  have hn : ‖Q a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hb)
  have hQb : Q (Q a) = Q a := hQ.idem a
  constructor
  · intro y
    rw [Qstep_apply, Qstep_apply, map_sub, map_smul, hQ.idem, hQb, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, ← hQ.symm (Q a) y, hQb]
    have e : (‖Q a‖ ^ 2)⁻¹ * (⟪Q a, y⟫ - (‖Q a‖ ^ 2)⁻¹ * ⟪Q a, y⟫ * ‖Q a‖ ^ 2) = 0 := by
      field_simp
      ring
    rw [e, zero_smul, sub_zero]
  · intro x y
    rw [Qstep_apply, Qstep_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hQ.symm x y, real_inner_comm (Q a) x]
    ring

/-- The determined part of `Ξ` after measuring the value `x` along `a`. -/
noncomputable def pistep (π : E) (Q : E →L[ℝ] E) (a : E) (x : ℝ) : E :=
  π + ((x - ⟪π, a⟫) / ‖Q a‖ ^ 2) • Q a

lemma pistep_of_eq_zero (π : E) (Q : E →L[ℝ] E) {a : E} (h : Q a = 0) (x : ℝ) :
    pistep π Q a x = π := by
  rw [pistep, h, smul_zero, add_zero]

/-! ## Measurability of the sequential run -/

section Measurability

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {O : Type*} [MeasurableSpace O] {q : ℕ} {m : Fin q → ℕ}

lemma measurable_upd (i : Idx q m) : Measurable fun p : Rec q m × ℝ => upd p.1 i p.2 := by
  unfold upd
  have h1 : Measurable fun p : Rec q m × ℝ => Function.update (p.1 i.1) i.2 p.2 :=
    (measurable_update' (a := i.2)).comp (f := fun p : Rec q m × ℝ => (p.1 i.1, p.2))
      (((measurable_pi_apply i.1).comp measurable_fst).prodMk measurable_snd)
  exact (measurable_update' (a := i.1)).comp
    (f := fun p : Rec q m × ℝ => (p.1, Function.update (p.1 i.1) i.2 p.2))
    (measurable_fst.prodMk h1)

lemma measurable_entry (P : MeasProcess E O q m) (ω : O) (i : Idx q m) :
    Measurable fun p : Rec q m × E × E => entry P ω p.2.1 p.2.2 p.1 i := by
  unfold entry
  have hz : Measurable fun p : Rec q m × E × E => ((ω, p.1) : O × Rec q m) :=
    measurable_const.prodMk measurable_fst
  have hlab : Measurable fun p : Rec q m × E × E => P.label i.1 (ω, p.1) :=
    (P.label_measurable i.1).comp hz
  have hbat : Measurable fun p : Rec q m × E × E => P.batch i.1 (ω, p.1) i.2 :=
    (measurable_pi_apply i.2).comp ((P.batch_measurable i.1).comp hz)
  refine Measurable.ite (measurableSet_eq_fun hlab measurable_const) ?_ ?_
  · exact (measurable_snd.fst).inner hbat
  · exact (measurable_snd.snd).inner hbat

lemma measurable_run (P : MeasProcess E O q m) (ω : O) :
    ∀ steps : List (Idx q m),
      Measurable fun p : Rec q m × E × E => run P ω p.2.1 p.2.2 steps p.1 := by
  intro steps
  induction steps with
  | nil => exact measurable_fst
  | cons i rest ih =>
    have h1 : Measurable fun p : Rec q m × E × E =>
        ((upd p.1 i (entry P ω p.2.1 p.2.2 p.1 i), p.2) : Rec q m × E × E) :=
      ((measurable_upd i).comp (measurable_fst.prodMk (measurable_entry P ω i))).prodMk
        measurable_snd
    exact ih.comp h1

end Measurability

/-! ## The sequential value and the link with the record -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {O : Type*} [MeasurableSpace O] {q : ℕ} {m : Fin q → ℕ}

/-- The value of `F` in the shared model, as an iterated integral of one-dimensional Gaussians
over the entries listed in `steps`, started from the record `z` in the state `(π, Q)`. -/
noncomputable def seqSh (P : MeasProcess E O q m) (ω : O) (F : Rec q m → ℝ≥0∞) :
    List (Idx q m) → Rec q m → E → (E →L[ℝ] E) → ℝ≥0∞
  | [], z, _, _ => F z
  | i :: rest, z, π, Q =>
      ∫⁻ x, seqSh P ω F rest (upd z i x) (pistep π Q (P.batch i.1 (ω, z) i.2) x)
          (Qstep Q (P.batch i.1 (ω, z) i.2))
        ∂(gaussianReal ⟪π, P.batch i.1 (ω, z) i.2⟫
          (Real.toNNReal (‖Q (P.batch i.1 (ω, z) i.2)‖ ^ 2)))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma entry_same (P : MeasProcess E O q m) (ω : O) (ξ : E) (z : Rec q m) (i : Idx q m) :
    entry P ω ξ ξ z i = ⟪ξ, P.batch i.1 (ω, z) i.2⟫ := by
  unfold entry
  split_ifs <;> rfl

lemma gaussianReal_affine (μ c : ℝ) :
    (gaussianReal 0 1).map (fun ζ : ℝ => μ + c * ζ) = gaussianReal μ (Real.toNNReal (c ^ 2)) := by
  have h1 : (fun ζ : ℝ => μ + c * ζ) = (fun x : ℝ => μ + x) ∘ (fun ζ : ℝ => c * ζ) := rfl
  rw [h1, ← Measure.map_map (measurable_const_add μ) (measurable_const_mul c),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · simp
  · ext
    simp [Real.toNNReal_of_nonneg (sq_nonneg c)]

/-- **Sequential Gaussian conditioning.** With `Ξ = π + Q G`, `G ∼ N(0, I_E)` and `Q` an
orthogonal projection, the expectation of `F` along the sequential run is the sequential value. -/
theorem seqSh_eq (P : MeasProcess E O q m) (ω : O) {F : Rec q m → ℝ≥0∞} (hF : Measurable F) :
    ∀ (steps : List (Idx q m)) (z : Rec q m) (π : E) (Q : E →L[ℝ] E), IsOProj Q →
      seqSh P ω F steps z π Q =
        ∫⁻ G, F (run P ω (π + Q G) (π + Q G) steps z) ∂stdGaussian E := by
  intro steps
  induction steps with
  | nil =>
    intro z π Q _
    simp [seqSh, run]
  | cons i rest ih =>
    intro z π Q hQ
    obtain ⟨a, ha⟩ : ∃ a : E, a = P.batch i.1 (ω, z) i.2 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : E, b = Q a := ⟨_, rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = ⟪π, a⟫ := ⟨_, rfl⟩
    have hentry : ∀ G : E, entry P ω (π + Q G) (π + Q G) z i = μ + ⟪G, b⟫ := by
      intro G
      rw [entry_same, ← ha, inner_add_left, hQ.symm G a, hμ, hb]
    have hrun : ∀ G : E, run P ω (π + Q G) (π + Q G) (i :: rest) z =
        run P ω (π + Q G) (π + Q G) rest (upd z i (μ + ⟪G, b⟫)) := by
      intro G
      rw [run, hentry G]
    have hLHS : seqSh P ω F (i :: rest) z π Q =
        ∫⁻ x, seqSh P ω F rest (upd z i x) (pistep π Q a x) (Qstep Q a)
          ∂(gaussianReal μ (Real.toNNReal (‖b‖ ^ 2))) := by
      rw [seqSh, ← ha, ← hb, ← hμ]
    rw [hLHS]
    simp_rw [hrun]
    by_cases hb0 : b = 0
    · -- a degenerate step: the value is determined
      have hQa : Q a = 0 := by rw [← hb]; exact hb0
      rw [hb0, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
        gaussianReal_zero_var, inner_zero_right, add_zero]
      rw [lintegral_dirac, pistep_of_eq_zero π Q hQa, Qstep_of_eq_zero Q hQa]
      exact ih (upd z i μ) π Q hQ
    · -- a genuine step: split off the coordinate along `e = b / ‖b‖`
      have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb0
      have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hb0
      obtain ⟨e, he⟩ : ∃ e : E, e = ‖b‖⁻¹ • b := ⟨_, rfl⟩
      have hen : ‖e‖ = 1 := by
        rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hbn]
      have hbe : b = ‖b‖ • e := by
        rw [he, smul_smul, mul_inv_cancel₀ hbn, one_smul]
      have hQb : Q b = b := by rw [hb]; exact hQ.idem a
      have hQe : Q e = e := by rw [he, map_smul, hQb]
      obtain ⟨Q', hQ'⟩ : ∃ Q' : E →L[ℝ] E, Q' = Qstep Q a := ⟨_, rfl⟩
      have hQ'proj : IsOProj Q' := by rw [hQ']; exact hQ.step a
      have hQ'app : ∀ y : E, Q' y = Q y - ⟪e, y⟫ • e := by
        intro y
        rw [hQ', Qstep_apply, ← hb]
        have h1 : ((‖b‖ ^ 2)⁻¹ * ⟪b, y⟫) • b = ⟪e, y⟫ • e := by
          rw [he, real_inner_smul_left, smul_smul]
          congr 1
          field_simp
        rw [h1]
      have hQ'e : Q' e = 0 := by
        rw [hQ'app, hQe, real_inner_self_eq_norm_sq, hen]
        simp
      have hinner : ∀ G : E, ⟪G, b⟫ = ‖b‖ * ⟪e, G⟫ := by
        intro G
        rw [real_inner_comm, he, real_inner_smul_left]
        field_simp
      -- the integrand as a function of the split coordinates
      obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℝ × E → ℝ≥0∞, Ψ = fun p =>
          F (run P ω (π + p.1 • e + Q' p.2) (π + p.1 • e + Q' p.2) rest
            (upd z i (μ + ‖b‖ * p.1))) := ⟨_, rfl⟩
      have hΨ : Measurable Ψ := by
        rw [hΨdef]
        have hξ : Measurable fun p : ℝ × E => π + p.1 • e + Q' p.2 :=
          (measurable_const.add (measurable_fst.smul_const e)).add
            (Q'.continuous.measurable.comp measurable_snd)
        have hz : Measurable fun p : ℝ × E => upd z i (μ + ‖b‖ * p.1) :=
          (measurable_upd i).comp
            (measurable_const.prodMk (measurable_const.add (measurable_fst.const_mul _)))
        exact hF.comp ((measurable_run P ω rest).comp (hz.prodMk (hξ.prodMk hξ)))
      have hsplit : ∀ G : E,
          F (run P ω (π + Q G) (π + Q G) rest (upd z i (μ + ⟪G, b⟫))) =
            Ψ (⟪e, G⟫, G - ⟪e, G⟫ • e) := by
        intro G
        have h1 : π + ⟪e, G⟫ • e + Q' (G - ⟪e, G⟫ • e) = π + Q G := by
          rw [map_sub, map_smul, hQ'e, smul_zero, sub_zero, hQ'app]
          abel
        rw [hΨdef]
        simp only
        rw [h1, hinner G]
      have hrest : ∀ (ζ : ℝ) (G : E), Ψ (ζ, G - ⟪e, G⟫ • e) =
          F (run P ω (π + ζ • e + Q' G) (π + ζ • e + Q' G) rest (upd z i (μ + ‖b‖ * ζ))) := by
        intro ζ G
        rw [hΨdef]
        simp only
        rw [map_sub, map_smul, hQ'e, smul_zero, sub_zero]
      have hSm : Measurable fun G : E => ((⟪e, G⟫, G - ⟪e, G⟫ • e) : ℝ × E) :=
        (measurable_const.inner measurable_id).prodMk
          (measurable_id.sub ((measurable_const.inner measurable_id).smul_const e))
      have hRm : Measurable fun G : E => G - ⟪e, G⟫ • e :=
        measurable_id.sub ((measurable_const.inner measurable_id).smul_const e)
      -- the right-hand side as an iterated integral
      have hRHS : ∫⁻ G, F (run P ω (π + Q G) (π + Q G) rest (upd z i (μ + ⟪G, b⟫)))
            ∂stdGaussian E =
          ∫⁻ ζ, seqSh P ω F rest (upd z i (μ + ‖b‖ * ζ)) (π + ζ • e) Q' ∂(gaussianReal 0 1) := by
        calc ∫⁻ G, F (run P ω (π + Q G) (π + Q G) rest (upd z i (μ + ⟪G, b⟫))) ∂stdGaussian E
            = ∫⁻ G, Ψ (⟪e, G⟫, G - ⟪e, G⟫ • e) ∂stdGaussian E :=
              lintegral_congr hsplit
          _ = ∫⁻ p, Ψ p ∂((stdGaussian E).map fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e)) :=
              (lintegral_map hΨ hSm).symm
          _ = ∫⁻ p, Ψ p
                ∂((gaussianReal 0 1).prod ((stdGaussian E).map fun G : E => G - ⟪e, G⟫ • e)) := by
              rw [stdGaussian_split e hen]
          _ = ∫⁻ ζ, ∫⁻ y, Ψ (ζ, y) ∂((stdGaussian E).map fun G : E => G - ⟪e, G⟫ • e)
                ∂(gaussianReal 0 1) := lintegral_prod _ hΨ.aemeasurable
          _ = ∫⁻ ζ, ∫⁻ G, Ψ (ζ, G - ⟪e, G⟫ • e) ∂stdGaussian E ∂(gaussianReal 0 1) := by
              refine lintegral_congr fun ζ => ?_
              exact lintegral_map (hΨ.comp (measurable_const.prodMk measurable_id)) hRm
          _ = ∫⁻ ζ, seqSh P ω F rest (upd z i (μ + ‖b‖ * ζ)) (π + ζ • e) Q'
                ∂(gaussianReal 0 1) := by
              refine lintegral_congr fun ζ => ?_
              rw [ih (upd z i (μ + ‖b‖ * ζ)) (π + ζ • e) Q' hQ'proj]
              exact lintegral_congr fun G => hrest ζ G
      rw [hRHS, ← gaussianReal_affine μ ‖b‖]
      -- change of variables `x = μ + ‖b‖ ζ`
      let T : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ ‖b‖ hbn).trans (MeasurableEquiv.addLeft μ)
      have hT : (fun ζ : ℝ => μ + ‖b‖ * ζ) = ⇑T := by
        funext ζ
        simp [T]
      rw [hT, lintegral_map_equiv]
      refine lintegral_congr fun ζ => ?_
      have hTζ : T ζ = μ + ‖b‖ * ζ := by rw [← hT]
      rw [hTζ, ← hQ']
      congr 1
      rw [pistep, ← hμ, ← hb, he, smul_smul]
      congr 2
      field_simp
      ring

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.SeqInd ====================

section

/-!
# Sequential Gaussian conditioning for the independent model

The independent model of Zhou, Suzuki, arXiv:2611.05813, §3.3 (p. 18): local batches measure
`Ξ^local` and far batches an independent copy `Ξ^far`. The state is a pair of states of the shared
model, `Ξ^local = π_l + Q_l G_l` and `Ξ^far = π_f + Q_f G_f`, and one scalar measurement updates the
component named by the label. `gauss_step` is the one-step computation with a general
continuation; `seqInd_eq` identifies the law of the record with the iterated integral.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

open SampQueryLB.WarmSLC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **One step of Gaussian conditioning.** For `Ξ = π + Q G` with `Q` an orthogonal projection,
measuring along `a` gives `x ∼ N(⟨π, a⟩, ‖Q a‖²)`, and given `x` the vector is again of the same
form with the updated state. `Φ` is an arbitrary measurable continuation. -/
theorem gauss_step {Q : E →L[ℝ] E} (hQ : IsOProj Q) (π a : E) {Φ : ℝ × E → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ G, Φ (⟪π + Q G, a⟫, π + Q G) ∂stdGaussian E =
      ∫⁻ x, ∫⁻ G, Φ (x, pistep π Q a x + Qstep Q a G) ∂stdGaussian E
        ∂(gaussianReal ⟪π, a⟫ (Real.toNNReal (‖Q a‖ ^ 2))) := by
  obtain ⟨b, hb⟩ : ∃ b : E, b = Q a := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = ⟪π, a⟫ := ⟨_, rfl⟩
  have hval : ∀ G : E, ⟪π + Q G, a⟫ = μ + ⟪G, b⟫ := by
    intro G
    rw [inner_add_left, hQ.symm G a, hμ, hb]
  simp_rw [hval]
  rw [← hμ, ← hb]
  by_cases hb0 : b = 0
  · have hQa : Q a = 0 := by rw [← hb]; exact hb0
    rw [hb0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
      gaussianReal_zero_var, inner_zero_right, add_zero]
    rw [lintegral_dirac, pistep_of_eq_zero π Q hQa, Qstep_of_eq_zero Q hQa]
  · have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb0
    obtain ⟨e, he⟩ : ∃ e : E, e = ‖b‖⁻¹ • b := ⟨_, rfl⟩
    have hen : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hbn]
    have hQb : Q b = b := by rw [hb]; exact hQ.idem a
    have hQe : Q e = e := by rw [he, map_smul, hQb]
    obtain ⟨Q', hQ'⟩ : ∃ Q' : E →L[ℝ] E, Q' = Qstep Q a := ⟨_, rfl⟩
    have hQ'app : ∀ y : E, Q' y = Q y - ⟪e, y⟫ • e := by
      intro y
      rw [hQ', Qstep_apply, ← hb]
      have h1 : ((‖b‖ ^ 2)⁻¹ * ⟪b, y⟫) • b = ⟪e, y⟫ • e := by
        rw [he, real_inner_smul_left, smul_smul]
        congr 1
        field_simp
      rw [h1]
    have hQ'e : Q' e = 0 := by
      rw [hQ'app, hQe, real_inner_self_eq_norm_sq, hen]
      simp
    have hinner : ∀ G : E, ⟪G, b⟫ = ‖b‖ * ⟪e, G⟫ := by
      intro G
      rw [real_inner_comm, he, real_inner_smul_left]
      field_simp
    obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℝ × E → ℝ≥0∞,
        Ψ = fun p => Φ (μ + ‖b‖ * p.1, π + p.1 • e + Q' p.2) := ⟨_, rfl⟩
    have hΨ : Measurable Ψ := by
      rw [hΨdef]
      have hξ : Measurable fun p : ℝ × E => π + p.1 • e + Q' p.2 :=
        (measurable_const.add (measurable_fst.smul_const e)).add
          (Q'.continuous.measurable.comp measurable_snd)
      exact hΦ.comp ((measurable_const.add (measurable_fst.const_mul _)).prodMk hξ)
    have hsplit : ∀ G : E, Φ (μ + ⟪G, b⟫, π + Q G) = Ψ (⟪e, G⟫, G - ⟪e, G⟫ • e) := by
      intro G
      have h1 : π + ⟪e, G⟫ • e + Q' (G - ⟪e, G⟫ • e) = π + Q G := by
        rw [map_sub, map_smul, hQ'e, smul_zero, sub_zero, hQ'app]
        abel
      rw [hΨdef]
      simp only
      rw [h1, hinner G]
    have hrest : ∀ (ζ : ℝ) (G : E),
        Ψ (ζ, G - ⟪e, G⟫ • e) = Φ (μ + ‖b‖ * ζ, π + ζ • e + Q' G) := by
      intro ζ G
      rw [hΨdef]
      simp only
      rw [map_sub, map_smul, hQ'e, smul_zero, sub_zero]
    have hSm : Measurable fun G : E => ((⟪e, G⟫, G - ⟪e, G⟫ • e) : ℝ × E) :=
      (measurable_const.inner measurable_id).prodMk
        (measurable_id.sub ((measurable_const.inner measurable_id).smul_const e))
    have hRm : Measurable fun G : E => G - ⟪e, G⟫ • e :=
      measurable_id.sub ((measurable_const.inner measurable_id).smul_const e)
    have hLHS : ∫⁻ G, Φ (μ + ⟪G, b⟫, π + Q G) ∂stdGaussian E =
        ∫⁻ ζ, ∫⁻ G, Φ (μ + ‖b‖ * ζ, π + ζ • e + Q' G) ∂stdGaussian E ∂(gaussianReal 0 1) := by
      calc ∫⁻ G, Φ (μ + ⟪G, b⟫, π + Q G) ∂stdGaussian E
          = ∫⁻ G, Ψ (⟪e, G⟫, G - ⟪e, G⟫ • e) ∂stdGaussian E := lintegral_congr hsplit
        _ = ∫⁻ p, Ψ p ∂((stdGaussian E).map fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e)) :=
            (lintegral_map hΨ hSm).symm
        _ = ∫⁻ p, Ψ p
              ∂((gaussianReal 0 1).prod ((stdGaussian E).map fun G : E => G - ⟪e, G⟫ • e)) := by
            rw [stdGaussian_split e hen]
        _ = ∫⁻ ζ, ∫⁻ y, Ψ (ζ, y) ∂((stdGaussian E).map fun G : E => G - ⟪e, G⟫ • e)
              ∂(gaussianReal 0 1) := lintegral_prod _ hΨ.aemeasurable
        _ = ∫⁻ ζ, ∫⁻ G, Ψ (ζ, G - ⟪e, G⟫ • e) ∂stdGaussian E ∂(gaussianReal 0 1) := by
            refine lintegral_congr fun ζ => ?_
            exact lintegral_map (hΨ.comp (measurable_const.prodMk measurable_id)) hRm
        _ = ∫⁻ ζ, ∫⁻ G, Φ (μ + ‖b‖ * ζ, π + ζ • e + Q' G) ∂stdGaussian E
              ∂(gaussianReal 0 1) := by
            refine lintegral_congr fun ζ => ?_
            exact lintegral_congr fun G => hrest ζ G
    rw [hLHS, ← gaussianReal_affine μ ‖b‖]
    let T : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ ‖b‖ hbn).trans (MeasurableEquiv.addLeft μ)
    have hT : (fun ζ : ℝ => μ + ‖b‖ * ζ) = ⇑T := by
      funext ζ
      simp [T]
    rw [hT, lintegral_map_equiv]
    refine lintegral_congr fun ζ => ?_
    have hTζ : T ζ = μ + ‖b‖ * ζ := by rw [← hT]
    have hpi : pistep π Q a (μ + ‖b‖ * ζ) = π + ζ • e := by
      rw [pistep, ← hμ, ← hb, he, smul_smul]
      congr 2
      field_simp
      ring
    rw [hTζ, ← hQ', hpi]

variable {O : Type*} [MeasurableSpace O] {q : ℕ} {m : Fin q → ℕ}

/-- The value of `F` in the independent model, as an iterated integral of one-dimensional
Gaussians: the state `(π_l, Q_l)` of the local coefficients and `(π_f, Q_f)` of the far ones. -/
noncomputable def seqInd (P : MeasProcess E O q m) (ω : O) (F : Rec q m → ℝ≥0∞) :
    List (Idx q m) → Rec q m → E → (E →L[ℝ] E) → E → (E →L[ℝ] E) → ℝ≥0∞
  | [], z, _, _, _, _ => F z
  | i :: rest, z, πl, Ql, πf, Qf =>
      if P.label i.1 (ω, z) then
        ∫⁻ x, seqInd P ω F rest (upd z i x) (pistep πl Ql (P.batch i.1 (ω, z) i.2) x)
            (Qstep Ql (P.batch i.1 (ω, z) i.2)) πf Qf
          ∂(gaussianReal ⟪πl, P.batch i.1 (ω, z) i.2⟫
            (Real.toNNReal (‖Ql (P.batch i.1 (ω, z) i.2)‖ ^ 2)))
      else
        ∫⁻ x, seqInd P ω F rest (upd z i x) πl Ql (pistep πf Qf (P.batch i.1 (ω, z) i.2) x)
            (Qstep Qf (P.batch i.1 (ω, z) i.2))
          ∂(gaussianReal ⟪πf, P.batch i.1 (ω, z) i.2⟫
            (Real.toNNReal (‖Qf (P.batch i.1 (ω, z) i.2)‖ ^ 2)))

/-- **Sequential Gaussian conditioning, independent model.** -/
theorem seqInd_eq (P : MeasProcess E O q m) (ω : O) {F : Rec q m → ℝ≥0∞} (hF : Measurable F) :
    ∀ (steps : List (Idx q m)) (z : Rec q m) (πl : E) (Ql : E →L[ℝ] E) (πf : E)
      (Qf : E →L[ℝ] E), IsOProj Ql → IsOProj Qf →
      seqInd P ω F steps z πl Ql πf Qf =
        ∫⁻ G : E × E, F (run P ω (πl + Ql G.1) (πf + Qf G.2) steps z)
          ∂((stdGaussian E).prod (stdGaussian E)) := by
  intro steps
  induction steps with
  | nil =>
    intro z πl Ql πf Qf _ _
    simp [seqInd, run]
  | cons i rest ih =>
    intro z πl Ql πf Qf hQl hQf
    obtain ⟨a, ha⟩ : ∃ a : E, a = P.batch i.1 (ω, z) i.2 := ⟨_, rfl⟩
    -- the continuation: value of the rest of the run, as a function of the measured value and
    -- of the two coefficient vectors
    have hcont : Measurable fun p : ℝ × E × E =>
        F (run P ω p.2.1 p.2.2 rest (upd z i p.1)) :=
      hF.comp ((measurable_run P ω rest).comp
        (((measurable_upd i).comp (measurable_const.prodMk measurable_fst)).prodMk
          measurable_snd))
    by_cases hlab : P.label i.1 (ω, z) = true
    · have hentry : ∀ ξl ξf : E, entry P ω ξl ξf z i = ⟪ξl, a⟫ := by
        intro ξl ξf
        rw [entry, if_pos hlab, ha]
      have hL : seqInd P ω F (i :: rest) z πl Ql πf Qf =
          ∫⁻ x, seqInd P ω F rest (upd z i x) (pistep πl Ql a x) (Qstep Ql a) πf Qf
            ∂(gaussianReal ⟪πl, a⟫ (Real.toNNReal (‖Ql a‖ ^ 2))) := by
        rw [seqInd, if_pos hlab, ← ha]
      rw [hL]
      -- integrate the far coefficients first
      obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ × E → ℝ≥0∞, Φ = fun p =>
          ∫⁻ G2, F (run P ω p.2 (πf + Qf G2) rest (upd z i p.1)) ∂stdGaussian E := ⟨_, rfl⟩
      have hΦ : Measurable Φ := by
        rw [hΦdef]
        have h1 : Measurable fun p : (ℝ × E) × E =>
            F (run P ω p.1.2 (πf + Qf p.2) rest (upd z i p.1.1)) :=
          hcont.comp ((measurable_fst.fst).prodMk ((measurable_fst.snd).prodMk
            (measurable_const.add (Qf.continuous.measurable.comp measurable_snd))))
        exact h1.lintegral_prod_right'
      have hprod : ∀ (x : ℝ) (π' : E) (Q' : E →L[ℝ] E),
          ∫⁻ G1, Φ (x, π' + Q' G1) ∂stdGaussian E =
            ∫⁻ G : E × E, F (run P ω (π' + Q' G.1) (πf + Qf G.2) rest (upd z i x))
              ∂((stdGaussian E).prod (stdGaussian E)) := by
        intro x π' Q'
        rw [hΦdef]
        have h2 : Measurable fun G : E × E =>
            F (run P ω (π' + Q' G.1) (πf + Qf G.2) rest (upd z i x)) :=
          hcont.comp (measurable_const.prodMk
            ((measurable_const.add (Q'.continuous.measurable.comp measurable_fst)).prodMk
              (measurable_const.add (Qf.continuous.measurable.comp measurable_snd))))
        exact (lintegral_prod _ h2.aemeasurable).symm
      have hrun : ∀ G : E × E, F (run P ω (πl + Ql G.1) (πf + Qf G.2) (i :: rest) z) =
          F (run P ω (πl + Ql G.1) (πf + Qf G.2) rest (upd z i ⟪πl + Ql G.1, a⟫)) := by
        intro G
        rw [run, hentry]
      have hmeas : Measurable fun G : E × E =>
          F (run P ω (πl + Ql G.1) (πf + Qf G.2) rest (upd z i ⟪πl + Ql G.1, a⟫)) := by
        have h3 : Measurable fun G : E × E => (⟪πl + Ql G.1, a⟫, πl + Ql G.1, πf + Qf G.2) :=
          ((measurable_const.add (Ql.continuous.measurable.comp measurable_fst)).inner
            measurable_const).prodMk
            ((measurable_const.add (Ql.continuous.measurable.comp measurable_fst)).prodMk
              (measurable_const.add (Qf.continuous.measurable.comp measurable_snd)))
        exact hcont.comp h3
      calc ∫⁻ x, seqInd P ω F rest (upd z i x) (pistep πl Ql a x) (Qstep Ql a) πf Qf
            ∂(gaussianReal ⟪πl, a⟫ (Real.toNNReal (‖Ql a‖ ^ 2)))
          = ∫⁻ x, ∫⁻ G1, Φ (x, pistep πl Ql a x + Qstep Ql a G1) ∂stdGaussian E
              ∂(gaussianReal ⟪πl, a⟫ (Real.toNNReal (‖Ql a‖ ^ 2))) := by
            refine lintegral_congr fun x => ?_
            rw [ih (upd z i x) _ _ πf Qf (hQl.step a) hQf, hprod]
        _ = ∫⁻ G1, Φ (⟪πl + Ql G1, a⟫, πl + Ql G1) ∂stdGaussian E :=
            (gauss_step hQl πl a hΦ).symm
        _ = ∫⁻ G1, ∫⁻ G2, F (run P ω (πl + Ql G1) (πf + Qf G2) rest
              (upd z i ⟪πl + Ql G1, a⟫)) ∂stdGaussian E ∂stdGaussian E := by
            rw [hΦdef]
        _ = ∫⁻ G : E × E, F (run P ω (πl + Ql G.1) (πf + Qf G.2) rest
              (upd z i ⟪πl + Ql G.1, a⟫)) ∂((stdGaussian E).prod (stdGaussian E)) :=
            (lintegral_prod _ hmeas.aemeasurable).symm
        _ = _ := (lintegral_congr hrun).symm
    · have hlab' : P.label i.1 (ω, z) = false := by simpa using hlab
      have hentry : ∀ ξl ξf : E, entry P ω ξl ξf z i = ⟪ξf, a⟫ := by
        intro ξl ξf
        rw [entry, if_neg hlab, ha]
      have hL : seqInd P ω F (i :: rest) z πl Ql πf Qf =
          ∫⁻ x, seqInd P ω F rest (upd z i x) πl Ql (pistep πf Qf a x) (Qstep Qf a)
            ∂(gaussianReal ⟪πf, a⟫ (Real.toNNReal (‖Qf a‖ ^ 2))) := by
        rw [seqInd, if_neg hlab, ← ha]
      rw [hL]
      -- integrate the local coefficients first
      obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ × E → ℝ≥0∞, Φ = fun p =>
          ∫⁻ G1, F (run P ω (πl + Ql G1) p.2 rest (upd z i p.1)) ∂stdGaussian E := ⟨_, rfl⟩
      have hΦ : Measurable Φ := by
        rw [hΦdef]
        have h1 : Measurable fun p : (ℝ × E) × E =>
            F (run P ω (πl + Ql p.2) p.1.2 rest (upd z i p.1.1)) :=
          hcont.comp ((measurable_fst.fst).prodMk
            ((measurable_const.add (Ql.continuous.measurable.comp measurable_snd)).prodMk
              measurable_fst.snd))
        exact h1.lintegral_prod_right'
      have hprod : ∀ (x : ℝ) (π' : E) (Q' : E →L[ℝ] E),
          ∫⁻ G2, Φ (x, π' + Q' G2) ∂stdGaussian E =
            ∫⁻ G : E × E, F (run P ω (πl + Ql G.1) (π' + Q' G.2) rest (upd z i x))
              ∂((stdGaussian E).prod (stdGaussian E)) := by
        intro x π' Q'
        rw [hΦdef]
        have h2 : Measurable fun G : E × E =>
            F (run P ω (πl + Ql G.1) (π' + Q' G.2) rest (upd z i x)) :=
          hcont.comp (measurable_const.prodMk
            ((measurable_const.add (Ql.continuous.measurable.comp measurable_fst)).prodMk
              (measurable_const.add (Q'.continuous.measurable.comp measurable_snd))))
        exact (lintegral_prod_symm _ h2.aemeasurable).symm
      have hrun : ∀ G : E × E, F (run P ω (πl + Ql G.1) (πf + Qf G.2) (i :: rest) z) =
          F (run P ω (πl + Ql G.1) (πf + Qf G.2) rest (upd z i ⟪πf + Qf G.2, a⟫)) := by
        intro G
        rw [run, hentry]
      have hmeas : Measurable fun G : E × E =>
          F (run P ω (πl + Ql G.1) (πf + Qf G.2) rest (upd z i ⟪πf + Qf G.2, a⟫)) := by
        have h3 : Measurable fun G : E × E => (⟪πf + Qf G.2, a⟫, πl + Ql G.1, πf + Qf G.2) :=
          ((measurable_const.add (Qf.continuous.measurable.comp measurable_snd)).inner
            measurable_const).prodMk
            ((measurable_const.add (Ql.continuous.measurable.comp measurable_fst)).prodMk
              (measurable_const.add (Qf.continuous.measurable.comp measurable_snd)))
        exact hcont.comp h3
      calc ∫⁻ x, seqInd P ω F rest (upd z i x) πl Ql (pistep πf Qf a x) (Qstep Qf a)
            ∂(gaussianReal ⟪πf, a⟫ (Real.toNNReal (‖Qf a‖ ^ 2)))
          = ∫⁻ x, ∫⁻ G2, Φ (x, pistep πf Qf a x + Qstep Qf a G2) ∂stdGaussian E
              ∂(gaussianReal ⟪πf, a⟫ (Real.toNNReal (‖Qf a‖ ^ 2))) := by
            refine lintegral_congr fun x => ?_
            rw [ih (upd z i x) πl Ql _ _ hQl (hQf.step a), hprod]
        _ = ∫⁻ G2, Φ (⟪πf + Qf G2, a⟫, πf + Qf G2) ∂stdGaussian E :=
            (gauss_step hQf πf a hΦ).symm
        _ = ∫⁻ G2, ∫⁻ G1, F (run P ω (πl + Ql G1) (πf + Qf G2) rest
              (upd z i ⟪πf + Qf G2, a⟫)) ∂stdGaussian E ∂stdGaussian E := by
            rw [hΦdef]
        _ = ∫⁻ G : E × E, F (run P ω (πl + Ql G.1) (πf + Qf G.2) rest
              (upd z i ⟪πf + Qf G.2, a⟫)) ∂((stdGaussian E).prod (stdGaussian E)) :=
            (lintegral_prod_symm _ hmeas.aemeasurable).symm
        _ = _ := (lintegral_congr hrun).symm

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.Machine ====================

section

/-!
# Adaptive scalar measurements with an auxiliary state

A general form of the sequential Gaussian conditioning of Zhou, Suzuki, arXiv:2611.05813, §3.2
(Lemma 3.4, p. 17). A *machine* measures the hidden vector `Ξ` along vectors chosen from an
auxiliary state, and updates the auxiliary state after each measurement. The full state is
`(s, π, Q)`: the auxiliary state, the determined part of `Ξ`, and the orthogonal projection onto the
unexplored directions, so that `Ξ = π + Q G` with a fresh standard Gaussian `G`.

* `Machine.run`: the deterministic run for a given `Ξ`;
* `Machine.chain`: the iterated integral of one-dimensional Gaussians;
* `Machine.chain_eq`: the joint law of the final state and `Ξ` (disintegration);
* `Machine.chain_mono_inv`: monotonicity of the chain in the terminal function, along states
  satisfying an invariant that is preserved by every admissible step.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Measurability of the updates -/

section Meas

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma measurable_clm_apply : Measurable fun p : (E →L[ℝ] E) × E => p.1 p.2 :=
  (continuous_fst.clm_apply continuous_snd).measurable

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_rankOne : Continuous fun b : E => (innerSL ℝ b).smulRight b := by
  have h : (fun b : E => (innerSL ℝ b).smulRight b) =
      fun b : E => (ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ b)) b := rfl
  rw [h]
  exact ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
    (innerSL ℝ (E := E)).continuous).clm_apply continuous_id

lemma measurable_Qstep : Measurable fun p : (E →L[ℝ] E) × E => Qstep p.1 p.2 := by
  unfold Qstep
  have hb : Measurable fun p : (E →L[ℝ] E) × E => p.1 p.2 := measurable_clm_apply
  exact measurable_fst.sub (((hb.norm.pow_const 2).inv).smul
    (continuous_rankOne.measurable.comp hb))

lemma measurable_pistep :
    Measurable fun p : E × (E →L[ℝ] E) × E × ℝ => pistep p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold pistep
  have hb : Measurable fun p : E × (E →L[ℝ] E) × E × ℝ => p.2.1 p.2.2.1 :=
    measurable_clm_apply.comp (measurable_snd.fst.prodMk measurable_snd.snd.fst)
  have hin : Measurable fun p : E × (E →L[ℝ] E) × E × ℝ => ⟪p.1, p.2.2.1⟫ :=
    measurable_fst.inner measurable_snd.snd.fst
  exact measurable_fst.add
    (((measurable_snd.snd.snd.sub hin).div (hb.norm.pow_const 2)).smul hb)

end Meas

/-! ## Machines -/

/-- A machine: the measurement vector of an instruction in an auxiliary state, and the new
auxiliary state after a measurement with value `x` in the state `(s, π, Q)`. -/
structure Machine (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S I : Type*) where
  vec : I → S → E
  aux : I → S → E → (E →L[ℝ] E) → ℝ → S

namespace Machine

variable {S I : Type*}

/-- The state after instruction `ι` with measured value `x`. -/
noncomputable def step (M : Machine E S I) (ι : I) (x : ℝ) (s : S × E × (E →L[ℝ] E)) :
    S × E × (E →L[ℝ] E) :=
  (M.aux ι s.1 s.2.1 s.2.2 x, pistep s.2.1 s.2.2 (M.vec ι s.1) x, Qstep s.2.2 (M.vec ι s.1))

/-- The deterministic run for the hidden vector `ξ`. -/
noncomputable def run (M : Machine E S I) (ξ : E) :
    List I → S × E × (E →L[ℝ] E) → S × E × (E →L[ℝ] E)
  | [], s => s
  | ι :: rest, s => run M ξ rest (M.step ι ⟪ξ, M.vec ι s.1⟫ s)

/-- The iterated integral of one-dimensional Gaussians. -/
noncomputable def chain (M : Machine E S I) (T : S × E × (E →L[ℝ] E) → ℝ≥0∞) :
    List I → S × E × (E →L[ℝ] E) → ℝ≥0∞
  | [], s => T s
  | ι :: rest, s =>
      ∫⁻ x, chain M T rest (M.step ι x s)
        ∂(gaussianReal ⟪s.2.1, M.vec ι s.1⟫ (Real.toNNReal (‖s.2.2 (M.vec ι s.1)‖ ^ 2)))

lemma run_append (M : Machine E S I) (ξ : E) :
    ∀ (l₁ l₂ : List I) (s : S × E × (E →L[ℝ] E)),
      M.run ξ (l₁ ++ l₂) s = M.run ξ l₂ (M.run ξ l₁ s) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ s; rfl
  | cons ι l₁ ih => intro l₂ s; exact ih l₂ _

/-- The invariant of the run for `ξ`: the undetermined part `ξ − π` lies in the range of the
orthogonal projection `Q`. -/
def Tinv (ξ : E) (s : S × E × (E →L[ℝ] E)) : Prop :=
  IsOProj s.2.2 ∧ s.2.2 (ξ - s.2.1) = ξ - s.2.1

lemma Tinv.step (M : Machine E S I) {ξ : E} {s : S × E × (E →L[ℝ] E)} (h : Tinv ξ s) (ι : I) :
    Tinv ξ (M.step ι ⟪ξ, M.vec ι s.1⟫ s) := by
  obtain ⟨hQ, hη⟩ := h
  obtain ⟨a, ha⟩ : ∃ a : E, a = M.vec ι s.1 := ⟨_, rfl⟩
  refine ⟨hQ.step _, ?_⟩
  show Qstep s.2.2 (M.vec ι s.1) (ξ - pistep s.2.1 s.2.2 (M.vec ι s.1) ⟪ξ, M.vec ι s.1⟫) =
    ξ - pistep s.2.1 s.2.2 (M.vec ι s.1) ⟪ξ, M.vec ι s.1⟫
  rw [← ha]
  have h1 : ⟪ξ, a⟫ - ⟪s.2.1, a⟫ = ⟪s.2.2 a, ξ - s.2.1⟫ := by
    rw [hQ.symm, hη, inner_sub_right, real_inner_comm ξ a, real_inner_comm s.2.1 a]
  have h2 : ξ - pistep s.2.1 s.2.2 a ⟪ξ, a⟫ = Qstep s.2.2 a (ξ - s.2.1) := by
    rw [Qstep_apply, hη, pistep, h1, div_eq_inv_mul]
    abel
  rw [h2, (hQ.step a).idem]

lemma Tinv.run (M : Machine E S I) {ξ : E} :
    ∀ (steps : List I) {s : S × E × (E →L[ℝ] E)}, Tinv ξ s → Tinv ξ (M.run ξ steps s) := by
  intro steps
  induction steps with
  | nil => intro s h; exact h
  | cons ι rest ih => intro s h; exact ih (h.step M ι)

lemma chain_const (M : Machine E S I) (c : ℝ≥0∞) :
    ∀ (steps : List I) (s : S × E × (E →L[ℝ] E)), M.chain (fun _ => c) steps s = c := by
  intro steps
  induction steps with
  | nil => intro s; rfl
  | cons ι rest ih =>
    intro s
    rw [chain]
    simp_rw [ih]
    rw [lintegral_const, measure_univ, mul_one]

/-- Monotonicity along an invariant. An admissible step measures an arbitrary value, except that a
degenerate step (`Q a = 0`) measures the predicted value `⟨π, a⟩`. -/
lemma chain_mono_inv (M : Machine E S I) (Inv : List I → S × E × (E →L[ℝ] E) → Prop)
    (hstep : ∀ (ι : I) (rest : List I) (s : S × E × (E →L[ℝ] E)) (x : ℝ), Inv (ι :: rest) s →
      (s.2.2 (M.vec ι s.1) = 0 → x = ⟪s.2.1, M.vec ι s.1⟫) → Inv rest (M.step ι x s))
    {T T' : S × E × (E →L[ℝ] E) → ℝ≥0∞} (hT : ∀ s, Inv [] s → T s ≤ T' s) :
    ∀ (steps : List I) (s : S × E × (E →L[ℝ] E)), Inv steps s →
      M.chain T steps s ≤ M.chain T' steps s := by
  intro steps
  induction steps with
  | nil => intro s hs; exact hT s hs
  | cons ι rest ih =>
    intro s hs
    rw [chain, chain]
    by_cases h0 : s.2.2 (M.vec ι s.1) = 0
    · rw [h0, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
        gaussianReal_zero_var]
      rw [lintegral_dirac, lintegral_dirac]
      exact ih _ (hstep ι rest s _ hs fun _ => rfl)
    · exact lintegral_mono fun x => ih _ (hstep ι rest s x hs fun h => absurd h h0)

section Disint

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S]

/-- The measurability requirements on a machine. -/
structure IsMeasurable (M : Machine E S I) : Prop where
  vec : ∀ ι, Measurable (M.vec ι)
  aux : ∀ ι, Measurable fun p : S × E × (E →L[ℝ] E) × ℝ => M.aux ι p.1 p.2.1 p.2.2.1 p.2.2.2

lemma measurable_step {M : Machine E S I} (hM : M.IsMeasurable) (ι : I) :
    Measurable fun p : ℝ × (S × E × (E →L[ℝ] E)) => M.step ι p.1 p.2 := by
  unfold step
  have hv : Measurable fun p : ℝ × (S × E × (E →L[ℝ] E)) => M.vec ι p.2.1 :=
    (hM.vec ι).comp measurable_snd.fst
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact (hM.aux ι).comp (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
      (measurable_snd.snd.snd.prodMk measurable_fst)))
  · exact measurable_pistep.comp (measurable_snd.snd.fst.prodMk
      (measurable_snd.snd.snd.prodMk (hv.prodMk measurable_fst)))
  · exact measurable_Qstep.comp (measurable_snd.snd.snd.prodMk hv)

lemma measurable_run {M : Machine E S I} (hM : M.IsMeasurable) :
    ∀ steps : List I, Measurable fun p : E × (S × E × (E →L[ℝ] E)) => M.run p.1 steps p.2 := by
  intro steps
  induction steps with
  | nil => exact measurable_snd
  | cons ι rest ih =>
    have hx : Measurable fun p : E × (S × E × (E →L[ℝ] E)) => ⟪p.1, M.vec ι p.2.1⟫ :=
      measurable_fst.inner ((hM.vec ι).comp measurable_snd.fst)
    have h1 : Measurable fun p : E × (S × E × (E →L[ℝ] E)) =>
        ((p.1, M.step ι ⟪p.1, M.vec ι p.2.1⟫ p.2) : E × (S × E × (E →L[ℝ] E))) :=
      measurable_fst.prodMk ((measurable_step hM ι).comp (hx.prodMk measurable_snd))
    exact ih.comp h1

/-- **Disintegration.** With `Ξ = π + Q G`, the expectation of a function of the final state of
the run and of `Ξ` is the chain of its conditional expectation given the final state. -/
theorem chain_eq {M : Machine E S I} (hM : M.IsMeasurable)
    {Φ : (S × E × (E →L[ℝ] E)) × E → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∀ (steps : List I) (s : S × E × (E →L[ℝ] E)), IsOProj s.2.2 →
      M.chain (fun s => ∫⁻ G, Φ (s, s.2.1 + s.2.2 G) ∂stdGaussian E) steps s =
        ∫⁻ G, Φ (M.run (s.2.1 + s.2.2 G) steps s, s.2.1 + s.2.2 G) ∂stdGaussian E := by
  intro steps
  induction steps with
  | nil =>
    intro s _
    rfl
  | cons ι rest ih =>
    intro s hQ
    obtain ⟨a, ha⟩ : ∃ a : E, a = M.vec ι s.1 := ⟨_, rfl⟩
    obtain ⟨Φ', hΦ'⟩ : ∃ Φ' : ℝ × E → ℝ≥0∞,
        Φ' = fun p => Φ (M.run p.2 rest (M.step ι p.1 s), p.2) := ⟨_, rfl⟩
    have hΦ'm : Measurable Φ' := by
      rw [hΦ']
      have h1 : Measurable fun p : ℝ × E => M.step ι p.1 s :=
        (measurable_step hM ι).comp (measurable_fst.prodMk measurable_const)
      exact hΦ.comp (((measurable_run hM rest).comp (measurable_snd.prodMk h1)).prodMk
        measurable_snd)
    have hL : M.chain (fun s => ∫⁻ G, Φ (s, s.2.1 + s.2.2 G) ∂stdGaussian E) (ι :: rest) s =
        ∫⁻ x, ∫⁻ G, Φ' (x, pistep s.2.1 s.2.2 a x + Qstep s.2.2 a G) ∂stdGaussian E
          ∂(gaussianReal ⟪s.2.1, a⟫ (Real.toNNReal (‖s.2.2 a‖ ^ 2))) := by
      rw [chain, ← ha]
      refine lintegral_congr fun x => ?_
      have hs' : IsOProj (M.step ι x s).2.2 := by
        show IsOProj (Qstep s.2.2 (M.vec ι s.1))
        exact hQ.step _
      rw [ih (M.step ι x s) hs', hΦ']
      show ∫⁻ G, Φ (M.run (pistep s.2.1 s.2.2 (M.vec ι s.1) x + Qstep s.2.2 (M.vec ι s.1) G) rest
          (M.step ι x s), pistep s.2.1 s.2.2 (M.vec ι s.1) x + Qstep s.2.2 (M.vec ι s.1) G)
          ∂stdGaussian E = _
      rw [← ha]
    have hR : ∀ G : E, Φ (M.run (s.2.1 + s.2.2 G) (ι :: rest) s, s.2.1 + s.2.2 G) =
        Φ' (⟪s.2.1 + s.2.2 G, a⟫, s.2.1 + s.2.2 G) := by
      intro G
      rw [hΦ', run, ← ha]
    rw [hL, lintegral_congr hR]
    exact (gauss_step hQ s.2.1 a hΦ'm).symm

end Disint

end Machine

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.OneDim ====================

section

/-!
# One-dimensional Gaussian comparisons

Two facts about `gaussianReal μ v` with `v ≠ 0`, used step by step in the proof of the Gaussian
decoupling theorem (Zhou, Suzuki, arXiv:2611.05813, Theorem 3, Facts 2 and 3, pp. 20–22):

* the density of `N(μ, v)` is the density of `N(μ', v')` times
  `√(v'/v) exp(−(x−μ)²/(2v) + (x−μ')²/(2v'))`, so an integral against `N(μ, v)` is bounded by an
  integral against `N(μ', v')` as soon as the integrands compare after multiplying by this ratio
  (no measurability of the integrands is needed);
* `∫ (x − μ)² / v dN(μ, v) = 1`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

/-- An integral against a nondegenerate Gaussian is a Lebesgue integral with the Gaussian
density, for an arbitrary integrand. -/
lemma lintegral_gaussianReal_eq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂(gaussianReal μ v) = ∫⁻ x, gaussianPDF μ v x * g x := by
  rw [gaussianReal_of_var_ne_zero μ hv,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_gaussianPDF μ v)
      (ae_of_all _ fun x => gaussianPDF_lt_top)]
  rfl

/-- The ratio of two Gaussian densities. -/
lemma gaussianPDFReal_eq_mul (μ μ' : ℝ) {v v' : ℝ≥0} (hv : v ≠ 0) (hv' : v' ≠ 0) (x : ℝ) :
    gaussianPDFReal μ v x = gaussianPDFReal μ' v' x *
      (Real.sqrt (v' / v) *
        Real.exp (-(x - μ) ^ 2 / (2 * v) + (x - μ') ^ 2 / (2 * v'))) := by
  have ha : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have ha' : (0 : ℝ) < v' := by exact_mod_cast pos_iff_ne_zero.2 hv'
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 ha
  have hs' : 0 < Real.sqrt v' := Real.sqrt_pos.2 ha'
  have h2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi) * Real.sqrt v :=
    Real.sqrt_mul (by positivity) _
  have e2 : Real.sqrt (2 * Real.pi * v') = Real.sqrt (2 * Real.pi) * Real.sqrt v' :=
    Real.sqrt_mul (by positivity) _
  have e3 : Real.sqrt ((v' : ℝ) / v) = Real.sqrt v' / Real.sqrt v := Real.sqrt_div ha'.le _
  have e4 : Real.exp (-(x - μ) ^ 2 / (2 * v)) =
      Real.exp (-(x - μ') ^ 2 / (2 * v')) *
        Real.exp (-(x - μ) ^ 2 / (2 * v) + (x - μ') ^ 2 / (2 * v')) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only
  rw [e1, e2, e3, e4]
  field_simp

/-- Comparison of integrals against two nondegenerate Gaussians through the density ratio. -/
lemma lintegral_gaussianReal_le_of_ratio (μ μ' : ℝ) {v v' : ℝ≥0} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (h g : ℝ → ℝ≥0∞)
    (hle : ∀ x, ENNReal.ofReal (Real.sqrt (v' / v) *
      Real.exp (-(x - μ) ^ 2 / (2 * v) + (x - μ') ^ 2 / (2 * v'))) * h x ≤ g x) :
    ∫⁻ x, h x ∂(gaussianReal μ v) ≤ ∫⁻ x, g x ∂(gaussianReal μ' v') := by
  rw [lintegral_gaussianReal_eq μ hv, lintegral_gaussianReal_eq μ' hv']
  refine lintegral_mono fun x => ?_
  show ENNReal.ofReal (gaussianPDFReal μ v x) * h x ≤
    ENNReal.ofReal (gaussianPDFReal μ' v' x) * g x
  rw [gaussianPDFReal_eq_mul μ μ' hv hv' x,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), mul_assoc]
  exact mul_le_mul_right (hle x) _

/-- `∫ (x − μ)² / v dN(μ, v) = 1`. -/
lemma lintegral_sq_div_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x, ENNReal.ofReal ((x - μ) ^ 2 / v) ∂(gaussianReal μ v) = 1 := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hmem : MemLp (fun x : ℝ => x) 2 (gaussianReal μ v) :=
    memLp_id_gaussianReal' 2 (by norm_num)
  have h1 : ∫⁻ x, ENNReal.ofReal ((x - μ) ^ 2) ∂(gaussianReal μ v) = ENNReal.ofReal v := by
    have h2 := evariance_eq_lintegral_ofReal (fun x : ℝ => x) (gaussianReal μ v)
    simp only [integral_id_gaussianReal] at h2
    rw [← h2, ← ofReal_variance hmem, variance_fun_id_gaussianReal]
  have h3 : ∀ x : ℝ, ENNReal.ofReal ((x - μ) ^ 2 / v) =
      ENNReal.ofReal ((x - μ) ^ 2) * ENNReal.ofReal ((v : ℝ)⁻¹) := by
    intro x
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [h3]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, h1, ← ENNReal.ofReal_mul hv0.le,
    mul_inv_cancel₀ hv0.ne', ENNReal.ofReal_one]

/-- `∫ (B + c (x − μ)² / v) dN(μ, v) = B + c` for `B, c ≥ 0`. -/
lemma lintegral_add_mul_sq_div_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {B c : ℝ}
    (hB : 0 ≤ B) (hc : 0 ≤ c) :
    ∫⁻ x, ENNReal.ofReal (B + c * ((x - μ) ^ 2 / v)) ∂(gaussianReal μ v) =
      ENNReal.ofReal (B + c) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have h : ∀ x : ℝ, ENNReal.ofReal (B + c * ((x - μ) ^ 2 / v)) =
      ENNReal.ofReal B + ENNReal.ofReal c * ENNReal.ofReal ((x - μ) ^ 2 / v) := by
    intro x
    rw [ENNReal.ofReal_add hB (mul_nonneg hc (div_nonneg (sq_nonneg _) hv0.le)),
      ENNReal.ofReal_mul hc]
  simp_rw [h]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sq_div_gaussianReal μ hv, mul_one,
    ENNReal.ofReal_add hB hc]

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.Core ====================

section

/-!
# The joint state of the shared and the independent model

Zhou, Suzuki, arXiv:2611.05813, proof of Theorem 3 (pp. 19–22). After some scalar measurements,
let `L_t`, `F_t` be the spans of the local and of the far measurement vectors used so far. The
shared model is in the state `(π, Q)` with `Q` the orthogonal projection with kernel `L_t ⊔ F_t`, and
the independent model in the states `(π_l, Q_l)`, `(π_f, Q_f)` with kernels `L_t`, `F_t`. Along a run
of the shared model the three are linked by `π_l = π − Q_l π`, `π_f = π − Q_f π` (`Core`).

The comparison of the two models uses the potential `Φ = ‖π_l‖² + ‖π_f‖² − ‖π‖²` in place of the
Gram matrices of the source: one scalar measurement changes `Φ` by
`(x − μ_ind)²/v_ind − (x − μ_sh)²/v_sh`, which is twice the exponent of the ratio of the two
one-dimensional Gaussian densities. With `‖P_L P_F‖ ≤ ρ` one has `v_sh ≥ (1 − ρ) v_ind`
(`Core.var_le`, Fact 1 of the source) and `Φ ≤ ρ ‖π‖²` (`Core.phi_le`).

* `Core.tilt_step`: one step of the tilted comparison (Fact 2 of the source in sequential form);
* `err_step`: one step of the bound for the expectation of `‖π‖²` (Fact 3).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Orthogonal projections -/

lemma IsOProj.inner_self {Q : E →L[ℝ] E} (hQ : IsOProj Q) (a : E) : ⟪Q a, a⟫ = ‖Q a‖ ^ 2 := by
  have h := hQ.symm a (Q a)
  rw [hQ.idem] at h
  rw [real_inner_comm, ← h, real_inner_self_eq_norm_sq]

lemma IsOProj.norm_le {Q : E →L[ℝ] E} (hQ : IsOProj Q) (y : E) : ‖Q y‖ ≤ ‖y‖ := by
  have h1 : ‖Q y‖ * ‖Q y‖ ≤ ‖Q y‖ * ‖y‖ := by
    rw [← sq, ← hQ.inner_self y]
    exact real_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (Q y)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h1 hpos

lemma Qstep_self {Q : E →L[ℝ] E} (hQ : IsOProj Q) (a : E) : Qstep Q a a = 0 := by
  by_cases hb : Q a = 0
  · rw [Qstep_of_eq_zero Q hb]; exact hb
  · have hn : ‖Q a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hb)
    rw [Qstep_apply, hQ.inner_self a, inv_mul_cancel₀ hn, one_smul, sub_self]

lemma Qstep_of_ker {Q : E →L[ℝ] E} (hQ : IsOProj Q) (a : E) {w : E} (hw : Q w = 0) :
    Qstep Q a w = 0 := by
  rw [Qstep_apply, hQ.symm a w, hw, inner_zero_right, mul_zero, zero_smul, sub_zero]

/-- Removing the direction `Q a` enlarges the kernel by `a`. -/
lemma IsOProj.ker_step {Q : E →L[ℝ] E} (hQ : IsOProj Q) {W : Submodule ℝ E}
    (hker : ∀ y, Q y = 0 ↔ y ∈ W) (a : E) (y : E) :
    Qstep Q a y = 0 ↔ y ∈ W ⊔ Submodule.span ℝ {a} := by
  constructor
  · intro h
    rw [Qstep_apply] at h
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (‖Q a‖ ^ 2)⁻¹ * ⟪Q a, y⟫ := ⟨_, rfl⟩
    rw [← hc] at h
    have h1 : Q (y - c • a) = 0 := by rw [map_sub, map_smul]; exact h
    rw [Submodule.mem_sup]
    exact ⟨y - c • a, (hker _).1 h1, c • a, Submodule.mem_span_singleton.2 ⟨c, rfl⟩,
      sub_add_cancel _ _⟩
  · intro h
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [map_add, map_smul, Qstep_of_ker hQ a ((hker w).2 hw), Qstep_self hQ a, smul_zero,
      add_zero]

lemma IsOProj.norm_pistep {Q : E →L[ℝ] E} (hQ : IsOProj Q) {π : E} (hπ : Q π = 0) {a : E}
    (ha : Q a ≠ 0) (x : ℝ) :
    ‖pistep π Q a x‖ ^ 2 = ‖π‖ ^ 2 + (x - ⟪π, a⟫) ^ 2 / ‖Q a‖ ^ 2 := by
  have hn : ‖Q a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have h0 : ⟪π, Q a⟫ = 0 := by rw [← hQ.symm π a, hπ, inner_zero_left]
  rw [pistep, norm_add_sq_real, real_inner_smul_right, h0, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  field_simp
  ring

lemma IsOProj.Qstep_pistep {Q : E →L[ℝ] E} (hQ : IsOProj Q) {π : E} (hπ : Q π = 0) (a : E)
    (x : ℝ) : Qstep Q a (pistep π Q a x) = 0 := by
  have h2 : Q (a - Q a) = 0 := by rw [map_sub, hQ.idem, sub_self]
  have h : Qstep Q a (Q a) = 0 := by
    have h1 : Qstep Q a (Q a) = Qstep Q a a - Qstep Q a (a - Q a) := by
      rw [← map_sub, sub_sub_cancel]
    rw [h1, Qstep_self hQ a, Qstep_of_ker hQ a h2, sub_zero]
  rw [pistep, map_add, map_smul, Qstep_of_ker hQ a hπ, zero_add, h, smul_zero]

/-! ## The joint state -/

/-- The linear-algebraic invariant of the joint state: `Q`, `Q_l`, `Q_f` are the orthogonal
projections with kernels `L_t ⊔ F_t`, `L_t`, `F_t`; `π` is orthogonal to the range of `Q`; and
`π_l`, `π_f` are the projections of `π` onto `L_t`, `F_t`. -/
structure Core (π : E) (Q : E →L[ℝ] E) (πl : E) (Ql : E →L[ℝ] E) (πf : E) (Qf : E →L[ℝ] E)
    (Lt Ft : Submodule ℝ E) : Prop where
  hQ : IsOProj Q
  hQl : IsOProj Ql
  hQf : IsOProj Qf
  kerQ : ∀ y, Q y = 0 ↔ y ∈ Lt ⊔ Ft
  kerQl : ∀ y, Ql y = 0 ↔ y ∈ Lt
  kerQf : ∀ y, Qf y = 0 ↔ y ∈ Ft
  Qπ : Q π = 0
  hπl : πl = π - Ql π
  hπf : πf = π - Qf π

/-- The potential `Φ = ‖π_l‖² + ‖π_f‖² − ‖π‖²`. -/
def Phi (π πl πf : E) : ℝ := ‖πl‖ ^ 2 + ‖πf‖ ^ 2 - ‖π‖ ^ 2

omit [InnerProductSpace ℝ E] in
lemma Phi_comm (π πl πf : E) : Phi π πl πf = Phi π πf πl := by
  unfold Phi
  ring

omit [InnerProductSpace ℝ E] in
lemma Phi_zero : Phi (0 : E) 0 0 = 0 := by
  simp [Phi]

/-- If `w` has inner products `‖x‖²`, `‖y‖²` with `x`, `y` and `|⟨x, y⟩| ≤ ρ ‖x‖ ‖y‖`, then
`‖x‖² + ‖y‖² ≤ (1 + ρ) ‖w‖²`. -/
lemma norm_sq_add_le_of_abs_inner {ρ : ℝ} (hρ : 0 ≤ ρ) {x y w : E} (hwx : ⟪w, x⟫ = ‖x‖ ^ 2)
    (hwy : ⟪w, y⟫ = ‖y‖ ^ 2) (hxy : |⟪x, y⟫| ≤ ρ * ‖x‖ * ‖y‖) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ (1 + ρ) * ‖w‖ ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ‖x‖ ^ 2 + ‖y‖ ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have h1 : s = ⟪w, x + y⟫ := by rw [inner_add_right, hwx, hwy, hs]
  have h2 : s ≤ ‖w‖ * ‖x + y‖ := by rw [h1]; exact real_inner_le_norm _ _
  have h3 : ‖x + y‖ ^ 2 ≤ (1 + ρ) * s := by
    have h4 := abs_le.1 hxy
    have h5 : 2 * (‖x‖ * ‖y‖) ≤ s := by rw [hs]; nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    have h6 : ρ * (2 * (‖x‖ * ‖y‖)) ≤ ρ * s := mul_le_mul_of_nonneg_left h5 hρ
    rw [norm_add_sq_real]
    nlinarith [h4.2, hs, h6]
  have h4 : s ^ 2 ≤ ‖w‖ ^ 2 * ((1 + ρ) * s) := by
    calc s ^ 2 ≤ (‖w‖ * ‖x + y‖) ^ 2 := pow_le_pow_left₀ hs0 h2 2
      _ = ‖w‖ ^ 2 * ‖x + y‖ ^ 2 := by ring
      _ ≤ ‖w‖ ^ 2 * ((1 + ρ) * s) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  rw [← hs]
  rcases eq_or_lt_of_le hs0 with h0 | hpos
  · rw [← h0]; positivity
  · have h5 : s * s ≤ (1 + ρ) * ‖w‖ ^ 2 * s := by nlinarith
    exact le_of_mul_le_mul_right h5 hpos

/-- `1/(1 − ρ) ≤ e^{2ρ}` for `0 ≤ ρ < 1/2`. -/
lemma one_div_one_sub_le_exp_sq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2) :
    1 / (1 - ρ) ≤ Real.exp ρ ^ 2 := by
  have h1 : 1 / (1 - ρ) ≤ 1 + 2 * ρ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hρ0 (by linarith : (0 : ℝ) ≤ 1 - 2 * ρ)]
  have h2 : 1 + 2 * ρ ≤ Real.exp (2 * ρ) := by
    have := Real.add_one_le_exp (2 * ρ)
    linarith
  have h3 : Real.exp ρ ^ 2 = Real.exp (2 * ρ) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h3]
  linarith

namespace Core

variable {π πl πf : E} {Q Ql Qf : E →L[ℝ] E} {Lt Ft : Submodule ℝ E}

/-- The initial state: nothing measured. -/
lemma init : Core (0 : E) (ContinuousLinearMap.id ℝ E) 0 (ContinuousLinearMap.id ℝ E) 0
    (ContinuousLinearMap.id ℝ E) ⊥ ⊥ where
  hQ := IsOProj.id
  hQl := IsOProj.id
  hQf := IsOProj.id
  kerQ := fun y => by simp
  kerQl := fun y => by simp
  kerQf := fun y => by simp
  Qπ := by simp
  hπl := by simp
  hπf := by simp

/-- The invariant is symmetric in the two groups. -/
lemma symm (h : Core π Q πl Ql πf Qf Lt Ft) : Core π Q πf Qf πl Ql Ft Lt where
  hQ := h.hQ
  hQl := h.hQf
  hQf := h.hQl
  kerQ := fun y => by rw [sup_comm]; exact h.kerQ y
  kerQl := h.kerQf
  kerQf := h.kerQl
  Qπ := h.Qπ
  hπl := h.hπf
  hπf := h.hπl

lemma Q_Ql (h : Core π Q πl Ql πf Qf Lt Ft) (y : E) : Q (Ql y) = Q y := by
  have h1 : Ql (y - Ql y) = 0 := by rw [map_sub, h.hQl.idem, sub_self]
  have h2 : Q (y - Ql y) = 0 := (h.kerQ _).2 (Submodule.mem_sup_left ((h.kerQl _).1 h1))
  rw [map_sub, sub_eq_zero] at h2
  exact h2.symm

lemma Ql_Q (h : Core π Q πl Ql πf Qf Lt Ft) (y : E) : Ql (Q y) = Q y := by
  refine ext_inner_right ℝ fun w => ?_
  rw [h.hQl.symm, h.hQ.symm y (Ql w), h.Q_Ql, ← h.hQ.symm]

lemma Ql_πl (h : Core π Q πl Ql πf Qf Lt Ft) : Ql πl = 0 := by
  rw [h.hπl, map_sub, h.hQl.idem, sub_self]

lemma inner_πl (h : Core π Q πl Ql πf Qf Lt Ft) (a : E) : ⟪πl, a⟫ = ⟪π, a⟫ - ⟪π, Ql a⟫ := by
  rw [h.hπl, inner_sub_left, h.hQl.symm]

lemma inner_πl_of_eq_zero (h : Core π Q πl Ql πf Qf Lt Ft) {a : E} (ha : Ql a = 0) :
    ⟪πl, a⟫ = ⟪π, a⟫ := by
  rw [h.inner_πl, ha, inner_zero_right, sub_zero]

lemma inner_π_πl (h : Core π Q πl Ql πf Qf Lt Ft) : ⟪π, πl⟫ = ‖πl‖ ^ 2 := by
  have h1 : π = πl + Ql π := by rw [h.hπl]; exact (sub_add_cancel _ _).symm
  have h2 : ⟪Ql π, πl⟫ = 0 := by rw [h.hQl.symm, h.Ql_πl, inner_zero_right]
  calc ⟪π, πl⟫ = ⟪πl + Ql π, πl⟫ := by rw [← h1]
    _ = ‖πl‖ ^ 2 := by rw [inner_add_left, h2, add_zero, real_inner_self_eq_norm_sq]

lemma Ql_ne (h : Core π Q πl Ql πf Qf Lt Ft) {a : E} (ha : Q a ≠ 0) : Ql a ≠ 0 := by
  intro h0
  apply ha
  rw [← h.Q_Ql, h0, map_zero]

/-- **Fact 1 (variances).** `v_sh ≥ (1 − ρ) v_ind` for a vector of the local group. -/
lemma var_le (h : Core π Q πl Ql πf Qf Lt Ft) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {L F : Submodule ℝ E} (hsep : ∀ x ∈ L, ∀ y ∈ F, |⟪x, y⟫| ≤ ρ * ‖x‖ * ‖y‖)
    (hLt : Lt ≤ L) (hFt : Ft ≤ F) {a : E} (ha : a ∈ L) :
    (1 - ρ) * ‖Ql a‖ ^ 2 ≤ ‖Q a‖ ^ 2 := by
  have h1 : Q (a - Q a) = 0 := by rw [map_sub, h.hQ.idem, sub_self]
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 ((h.kerQ _).1 h1)
  obtain ⟨u, hu⟩ : ∃ u : E, u = a - x := ⟨_, rfl⟩
  have hQa : Q a = u - y := by rw [hu, sub_sub, hxy, sub_sub_cancel]
  have huL : u ∈ L := by rw [hu]; exact L.sub_mem ha (hLt hx)
  have h2 := abs_le.1 (hsep u huL y (hFt hy))
  have h3 : 2 * (‖u‖ * ‖y‖) ≤ ‖u‖ ^ 2 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖y‖)]
  have h4 : ρ * (2 * (‖u‖ * ‖y‖)) ≤ ρ * (‖u‖ ^ 2 + ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h3 hρ0
  have h5 : (1 - ρ) * (‖u‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖Q a‖ ^ 2 := by
    rw [hQa, norm_sub_sq_real]
    nlinarith [h2.2]
  have h6 : ‖Ql a‖ ≤ ‖u‖ := by
    have e : Ql a = Ql u := by rw [hu, map_sub, (h.kerQl x).2 hx, sub_zero]
    rw [e]
    exact h.hQl.norm_le _
  have h7 : ‖Ql a‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
  have h8 : (1 - ρ) * ‖Ql a‖ ^ 2 ≤ (1 - ρ) * (‖u‖ ^ 2 + ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖y‖]) (by linarith)
  exact h8.trans h5

/-- A degenerate step of the shared model is degenerate in the independent model. -/
lemma Ql_eq_zero_of_var_le (_h : Core π Q πl Ql πf Qf Lt Ft) {ρ : ℝ} (hρ1 : ρ < 1 / 2) {a : E}
    (hvar : (1 - ρ) * ‖Ql a‖ ^ 2 ≤ ‖Q a‖ ^ 2) (hQa : Q a = 0) : Ql a = 0 := by
  rw [hQa, norm_zero] at hvar
  have h1 : ‖Ql a‖ ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - ρ) (sq_nonneg ‖Ql a‖)]
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h1 (sq_nonneg _)))

/-- The invariant after one scalar measurement along a vector of the local group. -/
lemma step (h : Core π Q πl Ql πf Qf Lt Ft) {a : E} (hdeg : Q a = 0 → Ql a = 0) (x : ℝ) :
    Core (pistep π Q a x) (Qstep Q a) (pistep πl Ql a x) (Qstep Ql a) πf Qf
      (Lt ⊔ Submodule.span ℝ {a}) Ft where
  hQ := h.hQ.step a
  hQl := h.hQl.step a
  hQf := h.hQf
  kerQ := fun y => by
    rw [sup_right_comm]
    exact h.hQ.ker_step h.kerQ a y
  kerQl := h.hQl.ker_step h.kerQl a
  kerQf := h.kerQf
  Qπ := h.hQ.Qstep_pistep h.Qπ a x
  hπl := by
    by_cases hQa : Q a = 0
    · have hQla := hdeg hQa
      rw [pistep_of_eq_zero π Q hQa, pistep_of_eq_zero πl Ql hQla, Qstep_of_eq_zero Ql hQla]
      exact h.hπl
    · have hn : ‖Q a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hQa)
      have e1 : Ql (pistep π Q a x) = Ql π + ((x - ⟪π, a⟫) / ‖Q a‖ ^ 2) • Q a := by
        rw [pistep, map_add, map_smul, h.Ql_Q]
      have e2 : ⟪Ql a, pistep π Q a x⟫ = x - ⟪πl, a⟫ := by
        rw [pistep, inner_add_right, real_inner_smul_right, h.hQl.symm a (Q a), h.Ql_Q,
          real_inner_comm (Q a) a, h.hQ.inner_self, h.inner_πl, real_inner_comm π (Ql a),
          div_mul_cancel₀ _ hn]
        ring
      rw [Qstep_apply, e1, e2, pistep, pistep, div_eq_inv_mul (x - ⟪πl, a⟫) (‖Ql a‖ ^ 2),
        h.hπl]
      abel
  hπf := by
    rw [pistep, map_add, map_smul, h.symm.Ql_Q a, h.hπf]
    abel

/-- `Φ ≤ ρ ‖π‖²`. -/
lemma phi_le (h : Core π Q πl Ql πf Qf Lt Ft) {ρ : ℝ} (hρ0 : 0 ≤ ρ) {L F : Submodule ℝ E}
    (hsep : ∀ x ∈ L, ∀ y ∈ F, |⟪x, y⟫| ≤ ρ * ‖x‖ * ‖y‖) (hLt : Lt ≤ L) (hFt : Ft ≤ F) :
    Phi π πl πf ≤ ρ * ‖π‖ ^ 2 := by
  have hxl : πl ∈ L := hLt ((h.kerQl _).1 h.Ql_πl)
  have hyf : πf ∈ F := hFt ((h.kerQf _).1 h.symm.Ql_πl)
  have h1 := norm_sq_add_le_of_abs_inner hρ0 h.inner_π_πl h.symm.inner_π_πl (hsep _ hxl _ hyf)
  unfold Phi
  linarith

/-- The change of the potential in a nondegenerate step. -/
lemma Phi_step (h : Core π Q πl Ql πf Qf Lt Ft) {a : E} (ha : Q a ≠ 0) (x : ℝ) :
    Phi (pistep π Q a x) (pistep πl Ql a x) πf =
      Phi π πl πf + ((x - ⟪πl, a⟫) ^ 2 / ‖Ql a‖ ^ 2 - (x - ⟪π, a⟫) ^ 2 / ‖Q a‖ ^ 2) := by
  unfold Phi
  rw [h.hQ.norm_pistep h.Qπ ha, h.hQl.norm_pistep h.Ql_πl (h.Ql_ne ha)]
  ring

/-- **One step of the tilted comparison.** If, after the step, the value `U` in the shared model
is at most `e^{c − Φ'/2}` times the value `W` in the independent model, then before the step the
same holds with `c + ρ`: the ratio of the two one-dimensional densities is
`√(v_ind/v_sh) e^{(Φ' − Φ)/2}` and `√(v_ind/v_sh) ≤ e^ρ`. -/
lemma tilt_step (h : Core π Q πl Ql πf Qf Lt Ft) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2)
    {a : E} (hvar : (1 - ρ) * ‖Ql a‖ ^ 2 ≤ ‖Q a‖ ^ 2) (c : ℝ) (U W : ℝ → ℝ≥0∞)
    (hUW : ∀ x, (Q a = 0 → x = ⟪π, a⟫) →
      U x ≤ ENNReal.ofReal (Real.exp (c - Phi (pistep π Q a x) (pistep πl Ql a x) πf / 2)) *
        W x) :
    ∫⁻ x, U x ∂(gaussianReal ⟪π, a⟫ (Real.toNNReal (‖Q a‖ ^ 2))) ≤
      ENNReal.ofReal (Real.exp (c + ρ - Phi π πl πf / 2)) *
        ∫⁻ x, W x ∂(gaussianReal ⟪πl, a⟫ (Real.toNNReal (‖Ql a‖ ^ 2))) := by
  by_cases hQa : Q a = 0
  · have hQla : Ql a = 0 := h.Ql_eq_zero_of_var_le hρ1 hvar hQa
    have hx := hUW ⟪π, a⟫ (fun _ => rfl)
    rw [pistep_of_eq_zero π Q hQa, pistep_of_eq_zero πl Ql hQla] at hx
    rw [h.inner_πl_of_eq_zero hQla, hQa, hQla, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
      gaussianReal_zero_var]
    rw [lintegral_dirac, lintegral_dirac]
    refine hx.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl)
    linarith
  · have hQla := h.Ql_ne hQa
    have hn : 0 < ‖Q a‖ ^ 2 := pow_pos (norm_pos_iff.2 hQa) 2
    have hnl : 0 < ‖Ql a‖ ^ 2 := pow_pos (norm_pos_iff.2 hQla) 2
    have hv : Real.toNNReal (‖Q a‖ ^ 2) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hn
    have hv' : Real.toNNReal (‖Ql a‖ ^ 2) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hnl
    have hcv : ((Real.toNNReal (‖Q a‖ ^ 2) : ℝ≥0) : ℝ) = ‖Q a‖ ^ 2 := Real.coe_toNNReal _ hn.le
    have hcv' : ((Real.toNNReal (‖Ql a‖ ^ 2) : ℝ≥0) : ℝ) = ‖Ql a‖ ^ 2 :=
      Real.coe_toNNReal _ hnl.le
    have hsq : Real.sqrt (‖Ql a‖ ^ 2 / ‖Q a‖ ^ 2) ≤ Real.exp ρ := by
      have h1 : ‖Ql a‖ ^ 2 / ‖Q a‖ ^ 2 ≤ 1 / (1 - ρ) := by
        rw [div_le_div_iff₀ hn (by linarith)]
        linarith
      calc Real.sqrt (‖Ql a‖ ^ 2 / ‖Q a‖ ^ 2) ≤ Real.sqrt (Real.exp ρ ^ 2) :=
            Real.sqrt_le_sqrt (h1.trans (one_div_one_sub_le_exp_sq hρ0 hρ1))
        _ = Real.exp ρ := Real.sqrt_sq (Real.exp_pos ρ).le
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_gaussianReal_le_of_ratio _ _ hv hv' U _ fun x => ?_
    rw [hcv, hcv']
    have hx := hUW x (fun h0 => absurd h0 hQa)
    rw [h.Phi_step hQa x] at hx
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt (‖Ql a‖ ^ 2 / ‖Q a‖ ^ 2) *
        Real.exp (-(x - ⟪π, a⟫) ^ 2 / (2 * ‖Q a‖ ^ 2) + (x - ⟪πl, a⟫) ^ 2 / (2 * ‖Ql a‖ ^ 2)) :=
      ⟨_, rfl⟩
    rw [← hR]
    have hR0 : 0 ≤ R := by rw [hR]; positivity
    have hreal : R * Real.exp (c - (Phi π πl πf +
        ((x - ⟪πl, a⟫) ^ 2 / ‖Ql a‖ ^ 2 - (x - ⟪π, a⟫) ^ 2 / ‖Q a‖ ^ 2)) / 2) ≤
        Real.exp (c + ρ - Phi π πl πf / 2) := by
      have e : -(x - ⟪π, a⟫) ^ 2 / (2 * ‖Q a‖ ^ 2) + (x - ⟪πl, a⟫) ^ 2 / (2 * ‖Ql a‖ ^ 2) +
          (c - (Phi π πl πf +
            ((x - ⟪πl, a⟫) ^ 2 / ‖Ql a‖ ^ 2 - (x - ⟪π, a⟫) ^ 2 / ‖Q a‖ ^ 2)) / 2) =
          c - Phi π πl πf / 2 := by
        ring
      rw [hR, mul_assoc, ← Real.exp_add, e]
      calc Real.sqrt (‖Ql a‖ ^ 2 / ‖Q a‖ ^ 2) * Real.exp (c - Phi π πl πf / 2)
          ≤ Real.exp ρ * Real.exp (c - Phi π πl πf / 2) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
        _ = Real.exp (c + ρ - Phi π πl πf / 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
    calc ENNReal.ofReal R * U x
        ≤ ENNReal.ofReal R * (ENNReal.ofReal (Real.exp (c - (Phi π πl πf +
            ((x - ⟪πl, a⟫) ^ 2 / ‖Ql a‖ ^ 2 - (x - ⟪π, a⟫) ^ 2 / ‖Q a‖ ^ 2)) / 2)) * W x) :=
          mul_le_mul' le_rfl hx
      _ = ENNReal.ofReal (R * Real.exp (c - (Phi π πl πf +
            ((x - ⟪πl, a⟫) ^ 2 / ‖Ql a‖ ^ 2 - (x - ⟪π, a⟫) ^ 2 / ‖Q a‖ ^ 2)) / 2)) * W x := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hR0]
      _ ≤ ENNReal.ofReal (Real.exp (c + ρ - Phi π πl πf / 2)) * W x :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl

end Core

/-- **One step of the bound for `‖π‖²`.** In a nondegenerate step `‖π‖²` grows by
`(x − μ)²/v`, whose mean under `N(μ, v)` is `1`. -/
lemma err_step {Q : E →L[ℝ] E} (hQ : IsOProj Q) {π : E} (hπ : Q π = 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (a : E) {A : ℝ} (hA : 0 ≤ A) (U V : ℝ → ℝ≥0∞)
    (hUV : ∀ x, (Q a = 0 → x = ⟪π, a⟫) →
      U x ≤ V x + ENNReal.ofReal (A + ρ / 2 * ‖pistep π Q a x‖ ^ 2)) :
    ∫⁻ x, U x ∂(gaussianReal ⟪π, a⟫ (Real.toNNReal (‖Q a‖ ^ 2))) ≤
      ∫⁻ x, V x ∂(gaussianReal ⟪π, a⟫ (Real.toNNReal (‖Q a‖ ^ 2))) +
        ENNReal.ofReal (A + ρ / 2 * (‖π‖ ^ 2 + 1)) := by
  by_cases hQa : Q a = 0
  · have hx := hUV ⟪π, a⟫ (fun _ => rfl)
    rw [pistep_of_eq_zero π Q hQa] at hx
    rw [hQa, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
      gaussianReal_zero_var]
    rw [lintegral_dirac, lintegral_dirac]
    refine hx.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    linarith
  · have hn : 0 < ‖Q a‖ ^ 2 := pow_pos (norm_pos_iff.2 hQa) 2
    have hv : Real.toNNReal (‖Q a‖ ^ 2) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hn
    have hcv : ((Real.toNNReal (‖Q a‖ ^ 2) : ℝ≥0) : ℝ) = ‖Q a‖ ^ 2 := Real.coe_toNNReal _ hn.le
    have hmeas : Measurable fun x : ℝ => ENNReal.ofReal (A + ρ / 2 * ‖π‖ ^ 2 +
        ρ / 2 * ((x - ⟪π, a⟫) ^ 2 / ((Real.toNNReal (‖Q a‖ ^ 2) : ℝ≥0) : ℝ))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul
        (((measurable_id.sub measurable_const).pow_const 2).div_const _)))
    calc ∫⁻ x, U x ∂(gaussianReal ⟪π, a⟫ (Real.toNNReal (‖Q a‖ ^ 2)))
        ≤ ∫⁻ x, (V x + ENNReal.ofReal (A + ρ / 2 * ‖π‖ ^ 2 +
            ρ / 2 * ((x - ⟪π, a⟫) ^ 2 / ((Real.toNNReal (‖Q a‖ ^ 2) : ℝ≥0) : ℝ))))
            ∂(gaussianReal ⟪π, a⟫ (Real.toNNReal (‖Q a‖ ^ 2))) := by
          refine lintegral_mono fun x => ?_
          have hx := hUV x (fun h0 => absurd h0 hQa)
          rw [hQ.norm_pistep hπ hQa x] at hx
          rw [hcv]
          refine hx.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
          ring
      _ = ∫⁻ x, V x ∂(gaussianReal ⟪π, a⟫ (Real.toNNReal (‖Q a‖ ^ 2))) +
            ENNReal.ofReal (A + ρ / 2 * ‖π‖ ^ 2 + ρ / 2) := by
          rw [lintegral_add_right _ hmeas, lintegral_add_mul_sq_div_gaussianReal _ hv
            (add_nonneg hA (mul_nonneg (by linarith) (sq_nonneg _))) (by linarith)]
      _ = _ := by
          congr 2
          ring

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Energy.FieldMachine ====================

section

/-!
# The run of a field algorithm as a sequence of scalar measurements

Zhou, Suzuki, arXiv:2611.05813, §5.1.1 (pp. 34–35). A round of an algorithm querying the field of
level `i` returns `(H_i(y_t), grad H_i(y_t))`, a batch of linear measurements of the coefficients. Here
each round is replaced by a list of scalar measurements, in the order fresh, then seen:

* fresh: for each block `k ≥ i` and each coordinate `c`, the derivative along the projection of
  the basis vector `e_c` onto the orthogonal complement of
  `K_{t,k} = span{y_{a,k} (a ≤ t), g_{a,k} (a < t)}`;
* seen: the value `Φ_i(y_t)`, and for each block `k ≥ i` the derivatives along the `2q` generators
  of `K_{t,k}` (those not yet available are `0`);
* close: the reply of the round is recorded. It is computed from the determined part `π` of the
  coefficients, which is legitimate because the measured vectors span all representers of the
  round.

The auxiliary state consists of the replies so far, the accumulated squared innovations of the
seen steps, and an extra component left to the user of the machine.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal ContDiff

namespace SampQueryLB.Dev.Energy

open SampQueryLB.WarmSLC OAI.LogConcaveSampling SampQueryLB.Dev.Gauss SampQueryLB.Dev.Tensor

/-! ## Removing a list of directions -/

section Fold

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma isOProj_foldl (us : List F) :
    ∀ Q : F →L[ℝ] F, IsOProj Q → IsOProj (us.foldl Qstep Q) := by
  induction us with
  | nil => intro Q hQ; exact hQ
  | cons u us ih => intro Q hQ; exact ih _ (hQ.step u)

lemma ker_foldl (us : List F) :
    ∀ (Q : F →L[ℝ] F) (W : Submodule ℝ F), IsOProj Q → (∀ y, Q y = 0 ↔ y ∈ W) →
      ∀ y, us.foldl Qstep Q y = 0 ↔ y ∈ W ⊔ Submodule.span ℝ {u | u ∈ us} := by
  induction us with
  | nil =>
    intro Q W _ hker y
    simp [hker y]
  | cons u us ih =>
    intro Q W hQ hker y
    rw [List.foldl_cons, ih (Qstep Q u) (W ⊔ Submodule.span ℝ {u}) (hQ.step u)
      (hQ.ker_step hker u) y]
    have hset : {x | x ∈ u :: us} = insert u {x | x ∈ us} := by
      ext x
      simp
    rw [hset, Submodule.span_insert, sup_assoc]

/-- The orthogonal projection onto the orthogonal complement of the span of a list. -/
noncomputable def projOut (us : List F) : F →L[ℝ] F :=
  us.foldl Qstep (ContinuousLinearMap.id ℝ F)

lemma projOut_isOProj (us : List F) : IsOProj (projOut us) :=
  isOProj_foldl us _ IsOProj.id

lemma projOut_ker (us : List F) (y : F) :
    projOut us y = 0 ↔ y ∈ Submodule.span ℝ {u | u ∈ us} := by
  have h := ker_foldl us (ContinuousLinearMap.id ℝ F) ⊥ IsOProj.id (fun y => by simp) y
  rw [bot_sup_eq] at h
  exact h

lemma projOut_apply_mem {us : List F} {u : F} (hu : u ∈ us) : projOut us u = 0 :=
  (projOut_ker us u).2 (Submodule.subset_span hu)

lemma inner_projOut_mem {us : List F} {u : F} (hu : u ∈ us) (v : F) :
    ⟪projOut us v, u⟫ = 0 := by
  rw [(projOut_isOProj us).symm, projOut_apply_mem hu, inner_zero_right]

lemma sub_projOut_mem (us : List F) (v : F) :
    v - projOut us v ∈ Submodule.span ℝ {u | u ∈ us} := by
  rw [← projOut_ker, map_sub, (projOut_isOProj us).idem, sub_self]

end Fold

variable {n : ℕ}

lemma measurable_foldl_Qstep {Y : Type*} [MeasurableSpace Y] (fs : List (Y → Point n))
    (hfs : ∀ f ∈ fs, Measurable f) :
    ∀ Q : Y → (Point n →L[ℝ] Point n), Measurable Q →
      Measurable fun y => (fs.map fun f => f y).foldl Qstep (Q y) := by
  induction fs with
  | nil => intro Q hQ; exact hQ
  | cons f fs ih =>
    intro Q hQ
    exact ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) (fun y => Qstep (Q y) (f y))
      (measurable_Qstep.comp (hQ.prodMk (hfs f List.mem_cons_self)))

/-! ## The directions of a round -/

variable {O : Type} [MeasurableSpace O] {q : ℕ}

/-- The indices of the generators of `K_{t,k}`: the queries and the gradients. -/
def kIdx (q : ℕ) : List (Fin q ⊕ Fin q) :=
  (List.finRange q).map Sum.inl ++ (List.finRange q).map Sum.inr

lemma mem_kIdx (j : Fin q ⊕ Fin q) : j ∈ kIdx q := by
  unfold kIdx
  rcases j with a | a
  · exact List.mem_append_left _ (List.mem_map.2 ⟨a, List.mem_finRange a, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.2 ⟨a, List.mem_finRange a, rfl⟩)

/-- The generators of `K_{t,k}`: `y_{a,k}` for `a ≤ t` and `g_{a,k}` for `a < t`. -/
noncomputable def Kgen (A : FieldAlg n O q) (w : O) (t : Fin q) (k : Lvl n) :
    Fin q ⊕ Fin q → Replies n q → Point n
  | Sum.inl a, r => if a ≤ t then blk (A.query a (w, r)) k else 0
  | Sum.inr a, r => if a < t then blk (r a).2 k else 0

noncomputable def Klist (A : FieldAlg n O q) (w : O) (t : Fin q) (k : Lvl n)
    (r : Replies n q) : List (Point n) :=
  (kIdx q).map fun j => Kgen A w t k j r

/-- The projection onto the orthogonal complement of `K_{t,k}`. -/
noncomputable def PK (A : FieldAlg n O q) (w : O) (t : Fin q) (k : Lvl n) (r : Replies n q) :
    Point n →L[ℝ] Point n :=
  projOut (Klist A w t k r)

lemma Kgen_mem_Klist (A : FieldAlg n O q) (w : O) (t : Fin q) (k : Lvl n)
    (j : Fin q ⊕ Fin q) (r : Replies n q) : Kgen A w t k j r ∈ Klist A w t k r :=
  List.mem_map.2 ⟨j, mem_kIdx j, rfl⟩

/-! ## Instructions -/

/-- The instructions of the machine. -/
inductive Inst (n q : ℕ)
  | fresh (t : Fin q) (k : Fin (hh n + 1)) (c : Fin n)
  | value (t : Fin q)
  | seen (t : Fin q) (k : Fin (hh n + 1)) (j : Fin q ⊕ Fin q)
  | close (t : Fin q)

/-- The measurement vector of an instruction. -/
noncomputable def fvec (A : FieldAlg n O q) (w : O) (i : Lvl n) :
    Inst n q → Replies n q → Coef n
  | .fresh t k c, r =>
      fderiv ℝ (featLevel i) (A.query t (w, r)) (emb k (PK A w t k r (EuclideanSpace.single c 1)))
  | .value t, r => featLevel i (A.query t (w, r))
  | .seen t k j, r => fderiv ℝ (featLevel i) (A.query t (w, r)) (emb k (Kgen A w t k j r))
  | .close _, _ => 0

/-- The replies after an instruction: a closing instruction records the reply of its round. -/
noncomputable def rAux (A : FieldAlg n O q) (w : O) (i : Lvl n) :
    Inst n q → Replies n q → Coef n → Replies n q
  | .close t, r, π => Function.update r t (replyOf i π (A.query t (w, r)))
  | .fresh _ _ _, r, _ => r
  | .value _, r, _ => r
  | .seen _ _ _, r, _ => r

lemma rAux_close (A : FieldAlg n O q) (w : O) (i : Lvl n) (t : Fin q) (r : Replies n q)
    (π : Coef n) :
    rAux A w i (Inst.close t) r π = Function.update r t (replyOf i π (A.query t (w, r))) := rfl

lemma rAux_fresh (A : FieldAlg n O q) (w : O) (i : Lvl n) (t : Fin q) (k : Fin (hh n + 1))
    (c : Fin n) (r : Replies n q) (π : Coef n) : rAux A w i (Inst.fresh t k c) r π = r := rfl

lemma rAux_value (A : FieldAlg n O q) (w : O) (i : Lvl n) (t : Fin q) (r : Replies n q)
    (π : Coef n) : rAux A w i (Inst.value t) r π = r := rfl

lemma rAux_seen (A : FieldAlg n O q) (w : O) (i : Lvl n) (t : Fin q) (k : Fin (hh n + 1))
    (j : Fin q ⊕ Fin q) (r : Replies n q) (π : Coef n) :
    rAux A w i (Inst.seen t k j) r π = r := rfl

/-- Whether the instruction is a seen step. -/
def isSeen : Inst n q → Bool
  | .value _ => true
  | .seen _ _ _ => true
  | _ => false

/-- The machine of a field algorithm at the seed `w`, with an extra component `X` of the
auxiliary state updated by `xaux`. -/
noncomputable def fieldMachine {X : Type*} (A : FieldAlg n O q) (w : O) (i : Lvl n)
    (xaux : Inst n q → Replies n q × ℝ × X → Coef n → (Coef n →L[ℝ] Coef n) → ℝ → X) :
    Machine (Coef n) (Replies n q × ℝ × X) (Inst n q) where
  vec ι s := fvec A w i ι s.1
  aux ι s π Q x :=
    (rAux A w i ι s.1 π,
      if isSeen ι then s.2.1 + (x - ⟪π, fvec A w i ι s.1⟫) ^ 2 / ‖Q (fvec A w i ι s.1)‖ ^ 2
      else s.2.1,
      xaux ι s π Q x)

/-- The blocks `≥ i`. -/
noncomputable def lvls (n : ℕ) (i : Lvl n) : List (Lvl n) := (List.finRange (hh n + 1)).filter fun k => i ≤ k

/-- The instructions of round `t`: fresh, value, seen, close. -/
noncomputable def roundSteps (i : Lvl n) (t : Fin q) : List (Inst n q) :=
  ((lvls n i).flatMap fun k => (List.finRange n).map fun c => Inst.fresh t k c) ++
    [Inst.value t] ++
    ((lvls n i).flatMap fun k => (kIdx q).map fun j => Inst.seen t k j) ++ [Inst.close t]

/-- All instructions, round by round. -/
noncomputable def allSteps (i : Lvl n) (q : ℕ) : List (Inst n q) := (List.finRange q).flatMap (roundSteps i)

/-! ## Measurability -/

lemma measurable_query (A : FieldAlg n O q) (w : O) (t : Fin q) :
    Measurable fun r : Replies n q => A.query t (w, r) :=
  (A.query_measurable t).comp (measurable_const.prodMk measurable_id)

lemma measurable_Kgen (A : FieldAlg n O q) (w : O) (t : Fin q) (k : Lvl n)
    (j : Fin q ⊕ Fin q) : Measurable (Kgen A w t k j) := by
  rcases j with a | a
  · by_cases h : a ≤ t
    · have e : Kgen A w t k (Sum.inl a) = fun r => blk (A.query a (w, r)) k := by
        funext r
        simp only [Kgen, if_pos h]
      rw [e]
      exact (contDiff_blk k).continuous.measurable.comp (measurable_query A w a)
    · have e : Kgen A w t k (Sum.inl a) = fun _ => 0 := by
        funext r
        simp only [Kgen, if_neg h]
      rw [e]
      exact measurable_const
  · by_cases h : a < t
    · have e : Kgen A w t k (Sum.inr a) = fun r => blk (r a).2 k := by
        funext r
        simp only [Kgen, if_pos h]
      rw [e]
      exact (contDiff_blk k).continuous.measurable.comp ((measurable_pi_apply a).snd)
    · have e : Kgen A w t k (Sum.inr a) = fun _ => 0 := by
        funext r
        simp only [Kgen, if_neg h]
      rw [e]
      exact measurable_const

lemma measurable_PK (A : FieldAlg n O q) (w : O) (t : Fin q) (k : Lvl n) :
    Measurable fun r : Replies n q => PK A w t k r := by
  have h := measurable_foldl_Qstep ((kIdx q).map fun j => Kgen A w t k j)
    (fun f hf => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hf
      exact measurable_Kgen A w t k j)
    (fun _ : Replies n q => ContinuousLinearMap.id ℝ (Point n)) measurable_const
  have e : (fun r : Replies n q => PK A w t k r) = fun r =>
      (((kIdx q).map fun j => Kgen A w t k j).map fun f => f r).foldl Qstep
        (ContinuousLinearMap.id ℝ (Point n)) := by
    funext r
    unfold PK projOut Klist
    rw [List.map_map]
    rfl
  rw [e]
  exact h

lemma continuous_fderiv_apply (i : Lvl n) :
    Continuous fun p : Point (dn n) × Point (dn n) => fderiv ℝ (featLevel i) p.1 p.2 :=
  ((continuous_fderiv_featLevel i).comp continuous_fst).clm_apply continuous_snd

lemma measurable_fvec (A : FieldAlg n O q) (w : O) (i : Lvl n) (ι : Inst n q) :
    Measurable (fvec A w i ι) := by
  cases ι with
  | fresh t k c =>
    have hv : Measurable fun r : Replies n q => emb k (PK A w t k r (EuclideanSpace.single c 1)) :=
      (emb k).continuous.measurable.comp
        (measurable_clm_apply.comp ((measurable_PK A w t k).prodMk measurable_const))
    exact (continuous_fderiv_apply i).measurable.comp ((measurable_query A w t).prodMk hv)
  | value t => exact (continuous_featLevel i).measurable.comp (measurable_query A w t)
  | seen t k j =>
    have hv : Measurable fun r : Replies n q => emb k (Kgen A w t k j r) :=
      (emb k).continuous.measurable.comp (measurable_Kgen A w t k j)
    exact (continuous_fderiv_apply i).measurable.comp ((measurable_query A w t).prodMk hv)
  | close t => exact measurable_const

lemma measurable_replyOf_query (A : FieldAlg n O q) (w : O) (i : Lvl n) (t : Fin q) :
    Measurable fun p : Replies n q × Coef n => replyOf i p.2 (A.query t (w, p.1)) := by
  have hc : Measurable fun p : Coef n × Point (dn n) => replyOf i p.1 p.2 :=
    (continuous_replyOf i).measurable
  have h2 : Measurable fun p : Replies n q × Coef n =>
      ((p.2, A.query t (w, p.1)) : Coef n × Point (dn n)) :=
    measurable_snd.prodMk ((measurable_query A w t).comp measurable_fst)
  have e : (fun p : Replies n q × Coef n => replyOf i p.2 (A.query t (w, p.1))) =
      (fun p : Coef n × Point (dn n) => replyOf i p.1 p.2) ∘
        fun p : Replies n q × Coef n => ((p.2, A.query t (w, p.1)) : Coef n × Point (dn n)) :=
    rfl
  rw [e]
  exact hc.comp h2

lemma measurable_rAux (A : FieldAlg n O q) (w : O) (i : Lvl n) (ι : Inst n q) :
    Measurable fun p : Replies n q × Coef n => rAux A w i ι p.1 p.2 := by
  cases ι with
  | close t =>
    rw [measurable_pi_iff]
    intro a
    by_cases h : a = t
    · have e2 : (fun p : Replies n q × Coef n => rAux A w i (Inst.close t) p.1 p.2 a) =
          fun p => replyOf i p.2 (A.query t (w, p.1)) := by
        funext p
        rw [rAux_close, h, Function.update_self]
      rw [e2]
      exact measurable_replyOf_query A w i t
    · have e2 : (fun p : Replies n q × Coef n => rAux A w i (Inst.close t) p.1 p.2 a) =
          fun p => p.1 a := by
        funext p
        rw [rAux_close, Function.update_of_ne h]
      rw [e2]
      exact (measurable_pi_apply a).comp measurable_fst
  | fresh t k c =>
    simp_rw [rAux_fresh]
    exact measurable_fst
  | value t =>
    simp_rw [rAux_value]
    exact measurable_fst
  | seen t k j =>
    simp_rw [rAux_seen]
    exact measurable_fst

/-- The machine is measurable as soon as the extra component is. -/
lemma fieldMachine_isMeasurable {X : Type*} [MeasurableSpace X] (A : FieldAlg n O q) (w : O)
    (i : Lvl n)
    (xaux : Inst n q → Replies n q × ℝ × X → Coef n → (Coef n →L[ℝ] Coef n) → ℝ → X)
    (hx : ∀ ι, Measurable fun p : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n) × ℝ =>
      xaux ι p.1 p.2.1 p.2.2.1 p.2.2.2) :
    (fieldMachine A w i xaux).IsMeasurable where
  vec ι := (measurable_fvec A w i ι).comp measurable_fst
  aux ι := by
    have ha : Measurable fun p : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n) × ℝ =>
        fvec A w i ι p.1.1 := (measurable_fvec A w i ι).comp measurable_fst.fst
    have hQa : Measurable fun p : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n) × ℝ =>
        p.2.2.1 (fvec A w i ι p.1.1) :=
      measurable_clm_apply.comp (measurable_snd.snd.fst.prodMk ha)
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (hx ι))
    · exact (measurable_rAux A w i ι).comp (measurable_fst.fst.prodMk measurable_snd.fst)
    · refine Measurable.ite (MeasurableSet.const _) ?_ measurable_fst.snd.fst
      exact measurable_fst.snd.fst.add
        (((measurable_snd.snd.snd.sub (measurable_snd.fst.inner ha)).pow_const 2).div
          (hQa.norm.pow_const 2))

end SampQueryLB.Dev.Energy

end

-- ==================== P2M.SampQueryLB.Energy.Replies ====================

section

/-!
# The machine reproduces the replies of the field oracle

Zhou, Suzuki, arXiv:2611.05813, §5.1 (p. 34): the history of an algorithm querying the field of
level `i` is generated by linear measurements of the coefficients, and the measurement space of
round `t` is spanned by `Φ_i(y_t)` and the derivatives `D_v Φ_i(y_t)`.

* `repr_mem_span`: the measurement vectors of a round span all representers of its query;
* `run_round`: after the instructions of round `t`, the recorded reply is the reply of the oracle
  for the hidden coefficients;
* `run_replies`: the replies recorded along the whole run are `FieldAlg.replies`, the fixed point
  reached by the platform's definition after `q` iterations.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal ContDiff

namespace SampQueryLB.Dev.Energy

open SampQueryLB.WarmSLC OAI.LogConcaveSampling SampQueryLB.Dev.Gauss SampQueryLB.Dev.Tensor

variable {n : ℕ} {O : Type} [MeasurableSpace O] {q : ℕ}

/-! ## The instructions of a round -/

/-- The measurement instructions of round `t`. -/
noncomputable def measSteps (i : Lvl n) (t : Fin q) : List (Inst n q) :=
  ((lvls n i).flatMap fun k => (List.finRange n).map fun c => Inst.fresh t k c) ++
    [Inst.value t] ++ ((lvls n i).flatMap fun k => (kIdx q).map fun j => Inst.seen t k j)

lemma roundSteps_eq (i : Lvl n) (t : Fin q) :
    roundSteps i t = measSteps i t ++ [Inst.close t] := rfl

/-- Whether the instruction closes a round. -/
def isClose : Inst n q → Bool
  | .close _ => true
  | _ => false

lemma mem_lvls {i k : Lvl n} : k ∈ lvls n i ↔ i ≤ k := by
  simp [lvls]

lemma fresh_mem_measSteps {i : Lvl n} (t : Fin q) {k : Lvl n} (hk : i ≤ k) (c : Fin n) :
    Inst.fresh t k c ∈ measSteps i t := by
  unfold measSteps
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  exact List.mem_flatMap.2 ⟨k, mem_lvls.2 hk, List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩⟩

lemma value_mem_measSteps (i : Lvl n) (t : Fin q) : Inst.value t ∈ measSteps i t := by
  unfold measSteps
  exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

lemma seen_mem_measSteps {i : Lvl n} (t : Fin q) {k : Lvl n} (hk : i ≤ k) (j : Fin q ⊕ Fin q) :
    Inst.seen t k j ∈ measSteps i t := by
  unfold measSteps
  refine List.mem_append_right _ ?_
  exact List.mem_flatMap.2 ⟨k, mem_lvls.2 hk, List.mem_map.2 ⟨j, mem_kIdx j, rfl⟩⟩

lemma not_close_of_mem_measSteps {i : Lvl n} {t : Fin q} {ι : Inst n q}
    (h : ι ∈ measSteps i t) : isClose ι = false := by
  unfold measSteps at h
  rcases List.mem_append.1 h with h1 | h1
  · rcases List.mem_append.1 h1 with h2 | h2
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 h2
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hk
      rfl
    · rw [List.mem_singleton.1 h2]
      rfl
  · obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 h1
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hk
    rfl

/-! ## The measurement vectors of a round span the representers -/

lemma sum_single (u : Point n) : ∑ c, u c • EuclideanSpace.single c (1 : ℝ) = u := by
  ext a
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp

/-- The vectors measured in round `t`, for the replies `r`. -/
noncomputable def roundVecs (A : FieldAlg n O q) (w : O) (i : Lvl n) (t : Fin q)
    (r : Replies n q) : List (Coef n) :=
  (measSteps i t).map fun ι => fvec A w i ι r

lemma repr_mem_span (A : FieldAlg n O q) (w : O) (i : Lvl n) (t : Fin q) (r : Replies n q) :
    featLevel i (A.query t (w, r)) ∈ Submodule.span ℝ {a | a ∈ roundVecs A w i t r} ∧
      ∀ v, fderiv ℝ (featLevel i) (A.query t (w, r)) v ∈
        Submodule.span ℝ {a | a ∈ roundVecs A w i t r} := by
  obtain ⟨Sp, hSp⟩ : ∃ Sp : Submodule ℝ (Coef n),
      Sp = Submodule.span ℝ {a | a ∈ roundVecs A w i t r} := ⟨_, rfl⟩
  rw [← hSp]
  have hmem : ∀ ι ∈ measSteps i t, fvec A w i ι r ∈ Sp := by
    intro ι hι
    rw [hSp]
    exact Submodule.subset_span (List.mem_map.2 ⟨ι, hι, rfl⟩)
  obtain ⟨y, hy⟩ : ∃ y : Point (dn n), y = A.query t (w, r) := ⟨_, rfl⟩
  rw [← hy]
  refine ⟨?_, ?_⟩
  · have h := hmem _ (value_mem_measSteps i t)
    rw [hy]
    exact h
  -- a direction in one block
  have hblock : ∀ (k : Lvl n) (u : Point n), fderiv ℝ (featLevel i) y (emb k u) ∈ Sp := by
    intro k u
    by_cases hk : i ≤ k
    · have hfresh : ∀ c : Fin n, fderiv ℝ (featLevel i) y
          (emb k (PK A w t k r (EuclideanSpace.single c 1))) ∈ Sp := by
        intro c
        have h := hmem _ (fresh_mem_measSteps t hk c)
        rw [hy]
        exact h
      have hseen : ∀ x ∈ Klist A w t k r, fderiv ℝ (featLevel i) y (emb k x) ∈ Sp := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
        have h := hmem _ (seen_mem_measSteps t hk j)
        rw [hy]
        exact h
      have h1 : fderiv ℝ (featLevel i) y (emb k (PK A w t k r u)) ∈ Sp := by
        have e : PK A w t k r u = ∑ c, u c • PK A w t k r (EuclideanSpace.single c 1) := by
          conv_lhs => rw [← sum_single u]
          rw [map_sum]
          exact Finset.sum_congr rfl fun c _ => map_smul _ _ _
        rw [e, map_sum, map_sum]
        refine Submodule.sum_mem _ fun c _ => ?_
        rw [map_smul, map_smul]
        exact Submodule.smul_mem _ _ (hfresh c)
      have h2 : fderiv ℝ (featLevel i) y (emb k (u - PK A w t k r u)) ∈ Sp := by
        have hle : Submodule.map ((fderiv ℝ (featLevel i) y).comp (emb k)).toLinearMap
            (Submodule.span ℝ {x | x ∈ Klist A w t k r}) ≤ Sp := by
          rw [Submodule.map_span_le]
          intro x hx
          exact hseen x hx
        exact hle (Submodule.mem_map_of_mem (sub_projOut_mem (Klist A w t k r) u))
      have e : emb k u = emb k (PK A w t k r u) + emb k (u - PK A w t k r u) := by
        rw [← map_add, add_sub_cancel]
      rw [e, map_add]
      exact Submodule.add_mem _ h1 h2
    · rw [fderiv_featLevel_emb_lower i (not_le.1 hk)]
      exact Submodule.zero_mem _
  intro v
  rw [← sum_emb_blk v, map_sum]
  exact Submodule.sum_mem _ fun k _ => hblock k (blk v k)

/-! ## One round of the run -/

section Run

variable {X : Type*} (A : FieldAlg n O q) (w : O) (i : Lvl n)
  (xaux : Inst n q → Replies n q × ℝ × X → Coef n → (Coef n →L[ℝ] Coef n) → ℝ → X)

lemma step_r (ι : Inst n q) (x : ℝ) (s : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n)) :
    ((fieldMachine A w i xaux).step ι x s).1.1 = rAux A w i ι s.1.1 s.2.1 := rfl

lemma step_Q (ι : Inst n q) (x : ℝ) (s : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n)) :
    ((fieldMachine A w i xaux).step ι x s).2.2 = Qstep s.2.2 (fvec A w i ι s.1.1) := rfl

lemma step_π (ι : Inst n q) (x : ℝ) (s : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n)) :
    ((fieldMachine A w i xaux).step ι x s).2.1 =
      pistep s.2.1 s.2.2 (fvec A w i ι s.1.1) x := rfl

lemma rAux_of_not_close {ι : Inst n q} (h : isClose ι = false) (r : Replies n q) (π : Coef n) :
    rAux A w i ι r π = r := by
  cases ι with
  | close t => exact absurd h (by simp [isClose])
  | fresh t k c => rfl
  | value t => rfl
  | seen t k j => rfl

/-- Measurement instructions do not change the replies, and remove their vectors from `Q`. -/
lemma run_meas (ξ : Coef n) :
    ∀ (steps : List (Inst n q)), (∀ ι ∈ steps, isClose ι = false) →
      ∀ s : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n),
        ((fieldMachine A w i xaux).run ξ steps s).1.1 = s.1.1 ∧
          ((fieldMachine A w i xaux).run ξ steps s).2.2 =
            (steps.map fun ι => fvec A w i ι s.1.1).foldl Qstep s.2.2 := by
  intro steps
  induction steps with
  | nil => intro _ s; exact ⟨rfl, rfl⟩
  | cons ι rest ih =>
    intro hsteps s
    have hι : isClose ι = false := hsteps ι List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (fun ι' hι' => hsteps ι' (List.mem_cons_of_mem _ hι'))
      ((fieldMachine A w i xaux).step ι ⟪ξ, (fieldMachine A w i xaux).vec ι s.1⟫ s)
    have hr : ((fieldMachine A w i xaux).step ι
        ⟪ξ, (fieldMachine A w i xaux).vec ι s.1⟫ s).1.1 = s.1.1 := by
      rw [step_r, rAux_of_not_close A w i hι]
    rw [hr, step_Q] at h2
    rw [hr] at h1
    exact ⟨h1, h2⟩

/-- **One round.** After the instructions of round `t` the recorded reply is the reply of the
oracle for the hidden coefficients, and the other replies are unchanged. -/
lemma run_round (ξ : Coef n) (t : Fin q)
    {s : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n)} (hs : Machine.Tinv ξ s) :
    ((fieldMachine A w i xaux).run ξ (roundSteps i t) s).1.1 =
        Function.update s.1.1 t (replyOf i ξ (A.query t (w, s.1.1))) ∧
      Machine.Tinv ξ ((fieldMachine A w i xaux).run ξ (roundSteps i t) s) := by
  refine ⟨?_, Machine.Tinv.run _ _ hs⟩
  rw [roundSteps_eq, Machine.run_append]
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = (fieldMachine A w i xaux).run ξ (measSteps i t) s := ⟨_, rfl⟩
  rw [← hs₁]
  obtain ⟨hr, hQ⟩ := run_meas A w i xaux ξ (measSteps i t)
    (fun ι hι => not_close_of_mem_measSteps hι) s
  rw [← hs₁] at hr hQ
  have hT : Machine.Tinv ξ s₁ := by
    rw [hs₁]
    exact Machine.Tinv.run _ _ hs
  obtain ⟨hOP, hη⟩ := hT
  -- `Q₁` annihilates the span of the vectors of the round
  have hkill : ∀ a ∈ Submodule.span ℝ {a | a ∈ roundVecs A w i t s.1.1}, s₁.2.2 a = 0 := by
    intro a ha
    rw [hQ]
    have hk := ker_foldl ((measSteps i t).map fun ι => fvec A w i ι s.1.1) s.2.2
      (LinearMap.ker (s.2.2 : Coef n →ₗ[ℝ] Coef n)) hs.1 (fun y => by simp) a
    exact hk.2 (Submodule.mem_sup_right ha)
  obtain ⟨hval, hder⟩ := repr_mem_span A w i t s.1.1
  -- the reply computed from the determined part is the reply for `ξ`
  have hreply : replyOf i s₁.2.1 (A.query t (w, s.1.1)) =
      replyOf i ξ (A.query t (w, s.1.1)) := by
    have e : ξ = s₁.2.1 + (ξ - s₁.2.1) := by abel
    conv_rhs => rw [e]
    refine (replyOf_add i _ _ _ ?_ ?_).symm
    · rw [← hη, hOP.symm, hkill _ hval, inner_zero_right]
    · intro v
      rw [← hη, hOP.symm, hkill _ (hder v), inner_zero_right]
  show ((fieldMachine A w i xaux).step (Inst.close t)
    ⟪ξ, (fieldMachine A w i xaux).vec (Inst.close t) s₁.1⟫ s₁).1.1 = _
  rw [step_r, rAux_close, hr, hreply]

end Run

/-! ## The whole run -/

section Whole

variable {X : Type*} (A : FieldAlg n O q) (w : O) (i : Lvl n)
  (xaux : Inst n q → Replies n q × ℝ × X → Coef n → (Coef n →L[ℝ] Coef n) → ℝ → X)

/-- The replies after the rounds of an increasing list. -/
lemma run_rounds (ξ : Coef n) :
    ∀ (ts : List (Fin q)), ts.Pairwise (· < ·) →
      ∀ s : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n), Machine.Tinv ξ s →
        (∀ t, t ∉ ts →
          ((fieldMachine A w i xaux).run ξ (ts.flatMap (roundSteps i)) s).1.1 t = s.1.1 t) ∧
        (∀ t ∈ ts, ((fieldMachine A w i xaux).run ξ (ts.flatMap (roundSteps i)) s).1.1 t =
          replyOf i ξ (A.query t
            (w, ((fieldMachine A w i xaux).run ξ (ts.flatMap (roundSteps i)) s).1.1))) ∧
        Machine.Tinv ξ ((fieldMachine A w i xaux).run ξ (ts.flatMap (roundSteps i)) s) := by
  intro ts
  induction ts with
  | nil =>
    intro _ s hs
    exact ⟨fun _ _ => rfl, fun t ht => absurd ht (by simp), hs⟩
  | cons t ts ih =>
    intro hpw s hs
    rw [List.pairwise_cons] at hpw
    rw [List.flatMap_cons, Machine.run_append]
    obtain ⟨hr1, hT1⟩ := run_round A w i xaux ξ t hs
    obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = (fieldMachine A w i xaux).run ξ (roundSteps i t) s := ⟨_, rfl⟩
    rw [← hs₁] at hr1 hT1 ⊢
    obtain ⟨ih1, ih2, ih3⟩ := ih hpw.2 s₁ hT1
    obtain ⟨r', hr'⟩ : ∃ r' : Replies n q,
        r' = ((fieldMachine A w i xaux).run ξ (ts.flatMap (roundSteps i)) s₁).1.1 := ⟨_, rfl⟩
    rw [← hr'] at ih1 ih2 ⊢
    have htts : t ∉ ts := fun h => lt_irrefl t (hpw.1 t h)
    refine ⟨?_, ?_, ih3⟩
    · intro t' ht'
      have h1 : t' ≠ t := fun e => ht' (by rw [e]; exact List.mem_cons_self)
      have h2 : t' ∉ ts := fun e => ht' (List.mem_cons_of_mem _ e)
      rw [ih1 t' h2, hr1, Function.update_of_ne h1]
    · intro t' ht'
      rcases List.mem_cons.1 ht' with rfl | ht'
      · rw [ih1 t' htts, hr1, Function.update_self]
        congr 1
        refine (A.query_nonanticipating t' w _ _ fun a ha => ?_).symm
        have h1 : a ∉ ts := fun e => lt_asymm ha (hpw.1 a e)
        rw [ih1 a h1, hr1, Function.update_of_ne (ne_of_lt ha)]
      · exact ih2 t' ht'

/-- A fixed point of one round of the oracle is the vector of replies of the platform
definition. -/
lemma replies_eq_of_fixed (f : Point (dn n) → ℝ) {r : Replies n q}
    (hr : ∀ t, r t = (f (A.query t (w, r)), gradient f (A.query t (w, r)))) :
    A.replies f w = r := by
  unfold FieldAlg.replies
  have hiter : ∀ m : ℕ, ∀ t : Fin q, (t : ℕ) < m →
      ((fun r t => (f (A.query t (w, r)), gradient f (A.query t (w, r))))^[m] 0 : Replies n q) t =
        r t := by
    intro m
    induction m with
    | zero => intro t ht; exact absurd ht (Nat.not_lt_zero _)
    | succ m ih =>
      intro t ht
      rw [Function.iterate_succ_apply', hr t]
      have hq : A.query t (w, ((fun r t => (f (A.query t (w, r)), gradient f (A.query t (w, r))))^[m]
          0 : Replies n q)) = A.query t (w, r) :=
        A.query_nonanticipating t w _ _ fun a ha => ih a (by
          have : (a : ℕ) < (t : ℕ) := ha
          omega)
      rw [hq]
  funext t
  exact hiter q t t.2

/-- **The machine reproduces the replies of the oracle.** -/
theorem run_replies (ξ : Coef n) (s2 : ℝ) (x : X) :
    ((fieldMachine A w i xaux).run ξ (allSteps i q)
        ((0, s2, x), 0, ContinuousLinearMap.id ℝ (Coef n))).1.1 = A.replies (field ξ i) w := by
  have hT : Machine.Tinv ξ (((0, s2, x), 0, ContinuousLinearMap.id ℝ (Coef n)) :
      (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n)) :=
    ⟨IsOProj.id, by simp⟩
  obtain ⟨_, h2, _⟩ := run_rounds A w i xaux ξ (List.finRange q) (List.pairwise_lt_finRange q)
    _ hT
  refine (replies_eq_of_fixed A w (field ξ i) fun t => ?_).symm
  exact h2 t (List.mem_finRange t)

end Whole

end SampQueryLB.Dev.Energy

end

-- ==================== P2M.SampQueryLB.Energy.Lift ====================

section

/-!
# The fresh and the seen part of the determined coefficients

Zhou, Suzuki, arXiv:2611.05813, Lemma 5.1 and Proposition 5.2 (pp. 35–38), as invariants of the
run. The kernel of `Q` (the measured directions) is split as `N ⊕ S`, the fresh and the seen
subspace. The fresh part is kept in coordinates: `lift r β = Σ_a D Φ_i(y_a) β_a` maps coefficient
vectors `β` to combinations of derivative representers, and the operator `Ψ` of the auxiliary
state satisfies `lift ∘ Ψ = P_N`, with `Ψ u` tangential at every query. So the fresh part of the
determined coefficients `π` is `lift (Ψ π)`, a combination of tangential derivative
representers with explicit coefficients, and `‖π − lift (Ψ π)‖²` is the energy of the seen part.

* `LInv`: the invariant;
* `LInv.fresh`: a fresh step enlarges `N` by `Q a` and updates `Ψ`;
* `LInv.seen`: a seen step enlarges `S` by `Q a` and adds the squared innovation to the energy.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal ContDiff

namespace SampQueryLB.Dev.Energy

open SampQueryLB.WarmSLC OAI.LogConcaveSampling SampQueryLB.Dev.Gauss SampQueryLB.Dev.Tensor

/-! ## Linear algebra -/

section LA

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma eq_zero_of_mem_of_orth {W : Submodule ℝ F} {x : F} (hx : x ∈ W)
    (h : ∀ y ∈ W, ⟪x, y⟫ = 0) : x = 0 :=
  inner_self_eq_zero.1 (h x hx)

/-- If `ker Q = L ⊔ R` with `L` orthogonal to `R` and `f` orthogonal to `R`, then the projection of `f` onto `ker Q` lies in
`L`. -/
lemma sub_proj_mem_left {Q : F →L[ℝ] F} (hQ : IsOProj Q) {L R : Submodule ℝ F}
    (hker : ∀ y, Q y = 0 ↔ y ∈ L ⊔ R) (hLR : ∀ x ∈ L, ∀ y ∈ R, ⟪x, y⟫ = 0) {f : F}
    (hf : ∀ y ∈ R, ⟪f, y⟫ = 0) : f - Q f ∈ L := by
  have h1 : Q (f - Q f) = 0 := by rw [map_sub, hQ.idem, sub_self]
  obtain ⟨l, hl, ρ, hρ, hsum⟩ := Submodule.mem_sup.1 ((hker _).1 h1)
  have hQρ : Q ρ = 0 := (hker ρ).2 (Submodule.mem_sup_right hρ)
  have h2 : ⟪f - Q f, ρ⟫ = 0 := by
    rw [inner_sub_left, hf ρ hρ, hQ.symm, hQρ, inner_zero_right, sub_zero]
  have h3 : ⟪ρ, ρ⟫ = 0 := by
    rw [← hsum, inner_add_left, hLR l hl ρ hρ, zero_add] at h2
    exact h2
  have h4 : ρ = 0 := inner_self_eq_zero.1 h3
  rw [← hsum, h4, add_zero]
  exact hl

lemma normalize_inner_smul (b : F) : ⟪‖b‖⁻¹ • b, b⟫ • (‖b‖⁻¹ • b) = b := by
  by_cases hb : b = 0
  · rw [hb]
    simp
  · have hn : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, smul_smul]
    have e : ‖b‖⁻¹ * ‖b‖ ^ 2 * ‖b‖⁻¹ = 1 := by
      field_simp
    rw [e, one_smul]

end LA

variable {n : ℕ} {O : Type} [MeasurableSpace O] {q : ℕ}

/-! ## Coefficient vectors and their lift -/

/-- Coefficient vectors: one direction for each query. -/
abbrev Cf (n q : ℕ) := Fin q → Point (dn n)

/-- `lift r β = Σ_a D Φ_i(y_a) β_a`. -/
noncomputable def lift (A : FieldAlg n O q) (w : O) (i : Lvl n) (r : Replies n q) (β : Cf n q) :
    Coef n :=
  ∑ a : Fin q, fderiv ℝ (featLevel i) (A.query a (w, r)) (β a)

section LiftLemmas

variable (A : FieldAlg n O q) (w : O) (i : Lvl n) (r : Replies n q)

lemma lift_add (β β' : Cf n q) : lift A w i r (β + β') = lift A w i r β + lift A w i r β' := by
  unfold lift
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.add_apply, map_add]

lemma lift_smul (c : ℝ) (β : Cf n q) : lift A w i r (c • β) = c • lift A w i r β := by
  unfold lift
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, map_smul]

lemma lift_sub (β β' : Cf n q) : lift A w i r (β - β') = lift A w i r β - lift A w i r β' := by
  unfold lift
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.sub_apply, map_sub]

lemma lift_single (t : Fin q) (d : Point (dn n)) :
    lift A w i r (Pi.single t d) = fderiv ℝ (featLevel i) (A.query t (w, r)) d := by
  unfold lift
  rw [Finset.sum_eq_single t]
  · rw [Pi.single_eq_same]
  · intro a _ ha
    rw [Pi.single_eq_of_ne ha, map_zero]
  · intro h
    exact absurd (Finset.mem_univ t) h

end LiftLemmas

/-! ## The update of the coefficient operator -/

/-- The direction of a fresh instruction. -/
noncomputable def freshDir (A : FieldAlg n O q) (w : O) (t : Fin q) (k : Lvl n) (c : Fin n)
    (r : Replies n q) : Point (dn n) :=
  emb k (PK A w t k r (EuclideanSpace.single c 1))

/-- The update of `Ψ` at a fresh step with measurement vector `a` in the direction `d` of round
`t`. -/
noncomputable def gammaStep (Ψ : Coef n →L[ℝ] Cf n q) (Q : Coef n →L[ℝ] Coef n) (a : Coef n)
    (t : Fin q) (d : Point (dn n)) : Coef n →L[ℝ] Cf n q :=
  Ψ + (innerSL ℝ (‖Q a‖⁻¹ • Q a)).smulRight (‖Q a‖⁻¹ • (Pi.single t d - Ψ a))

lemma gammaStep_apply (Ψ : Coef n →L[ℝ] Cf n q) (Q : Coef n →L[ℝ] Coef n) (a : Coef n)
    (t : Fin q) (d : Point (dn n)) (u : Coef n) :
    gammaStep Ψ Q a t d u =
      Ψ u + ⟪‖Q a‖⁻¹ • Q a, u⟫ • (‖Q a‖⁻¹ • (Pi.single t d - Ψ a)) := by
  rfl

/-! ## The invariant -/

/-- The invariant: `ker Q = N ⊕ S`, `lift ∘ Ψ = P_N` with tangential coefficients supported on the
rounds before `c`, the energy of the seen part is at most `s2`, and the tangential derivative
representers of the rounds before `c` are orthogonal to `S`. -/
structure LInv (A : FieldAlg n O q) (w : O) (i : Lvl n) (c : ℕ) (r : Replies n q) (s2 : ℝ)
    (Ψ : Coef n →L[ℝ] Cf n q) (π : Coef n) (Q : Coef n →L[ℝ] Coef n)
    (N S : Submodule ℝ (Coef n)) : Prop where
  hQ : IsOProj Q
  Qπ : Q π = 0
  ker : ∀ y, Q y = 0 ↔ y ∈ N ⊔ S
  orth : ∀ x ∈ N, ∀ y ∈ S, ⟪x, y⟫ = 0
  liftN : ∀ u, lift A w i r (Ψ u) ∈ N
  liftO : ∀ u, ∀ x ∈ N, ⟪u - lift A w i r (Ψ u), x⟫ = 0
  tang : ∀ u (a : Fin q) (l : Lvl n), ⟪blk (A.query a (w, r)) l, blk (Ψ u a) l⟫ = 0
  supp : ∀ u (a : Fin q), c ≤ (a : ℕ) → Ψ u a = 0
  seen : ‖π - lift A w i r (Ψ π)‖ ^ 2 ≤ s2
  kS : ∀ a : Fin q, (a : ℕ) < c → ∀ (k : Lvl n) (v : Point n),
    (∀ g ∈ Klist A w a k r, ⟪g, v⟫ = 0) →
      ∀ x ∈ S, ⟪fderiv ℝ (featLevel i) (A.query a (w, r)) (emb k v), x⟫ = 0

namespace LInv

variable {A : FieldAlg n O q} {w : O} {i : Lvl n} {c : ℕ} {r : Replies n q} {s2 : ℝ}
  {Ψ : Coef n →L[ℝ] Cf n q} {π : Coef n} {Q : Coef n →L[ℝ] Coef n} {N S : Submodule ℝ (Coef n)}

lemma Q_of_memN (h : LInv A w i c r s2 Ψ π Q N S) {x : Coef n} (hx : x ∈ N) : Q x = 0 :=
  (h.ker x).2 (Submodule.mem_sup_left hx)

lemma Q_of_memS (h : LInv A w i c r s2 Ψ π Q N S) {x : Coef n} (hx : x ∈ S) : Q x = 0 :=
  (h.ker x).2 (Submodule.mem_sup_right hx)

/-- The range of `Q` is orthogonal to its kernel. -/
lemma inner_Q_of_ker (h : LInv A w i c r s2 Ψ π Q N S) (a : Coef n) {y : Coef n} (hy : Q y = 0) :
    ⟪Q a, y⟫ = 0 := by
  rw [h.hQ.symm, hy, inner_zero_right]

/-- A vector orthogonal to `N` has zero lift. -/
lemma lift_eq_zero (h : LInv A w i c r s2 Ψ π Q N S) {u : Coef n} (hu : ∀ x ∈ N, ⟪u, x⟫ = 0) :
    lift A w i r (Ψ u) = 0 := by
  refine eq_zero_of_mem_of_orth (h.liftN u) fun x hx => ?_
  have h1 := h.liftO u x hx
  rw [inner_sub_left, hu x hx, zero_sub, neg_eq_zero] at h1
  exact h1

lemma lift_Q (h : LInv A w i c r s2 Ψ π Q N S) (a : Coef n) : lift A w i r (Ψ (Q a)) = 0 :=
  h.lift_eq_zero fun _ hx => h.inner_Q_of_ker a (h.Q_of_memN hx)

/-- For a vector orthogonal to `S`, the projection onto `ker Q` is the lift. -/
lemma lift_of_orthS (h : LInv A w i c r s2 Ψ π Q N S) {a : Coef n}
    (ha : ∀ x ∈ S, ⟪a, x⟫ = 0) : lift A w i r (Ψ a) = a - Q a := by
  have h1 : Q (a - Q a) = 0 := by rw [map_sub, h.hQ.idem, sub_self]
  obtain ⟨ν, hν, ρ, hρ, hsum⟩ := Submodule.mem_sup.1 ((h.ker _).1 h1)
  have h2 : ⟪a - Q a, ρ⟫ = 0 := by
    rw [inner_sub_left, ha ρ hρ, h.inner_Q_of_ker a (h.Q_of_memS hρ), sub_zero]
  have h3 : ρ = 0 := by
    rw [← hsum, inner_add_left, h.orth ν hν ρ hρ, zero_add] at h2
    exact inner_self_eq_zero.1 h2
  have hN : a - Q a ∈ N := by
    rw [← hsum, h3, add_zero]
    exact hν
  have h4 : lift A w i r (Ψ a) - (a - Q a) = 0 := by
    refine eq_zero_of_mem_of_orth (N.sub_mem (h.liftN a) hN) fun x hx => ?_
    have h5 := h.liftO a x hx
    have h6 := h.inner_Q_of_ker a (h.Q_of_memN hx)
    have e : lift A w i r (Ψ a) - (a - Q a) = Q a - (a - lift A w i r (Ψ a)) := by abel
    rw [e, inner_sub_left, h5, h6, sub_zero]
  exact sub_eq_zero.1 h4

/-- **A fresh step.** -/
theorem fresh (h : LInv A w i c r s2 Ψ π Q N S) (t : Fin q) (ht : (t : ℕ) < c) (k : Lvl n)
    (cc : Fin n) (x : ℝ) :
    LInv A w i c r s2
      (gammaStep Ψ Q (fvec A w i (.fresh t k cc) r) t (freshDir A w t k cc r))
      (pistep π Q (fvec A w i (.fresh t k cc) r) x) (Qstep Q (fvec A w i (.fresh t k cc) r))
      (N ⊔ Submodule.span ℝ {Q (fvec A w i (.fresh t k cc) r)}) S := by
  obtain ⟨d, hd⟩ : ∃ d : Point (dn n), d = freshDir A w t k cc r := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Coef n, a = fvec A w i (.fresh t k cc) r := ⟨_, rfl⟩
  rw [← hd, ← ha]
  have had : a = fderiv ℝ (featLevel i) (A.query t (w, r)) d := by rw [ha, hd]; rfl
  obtain ⟨b, hb⟩ : ∃ b : Coef n, b = Q a := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Coef n, e = ‖b‖⁻¹ • b := ⟨_, rfl⟩
  obtain ⟨βn, hβn⟩ : ∃ βn : Cf n q, βn = ‖b‖⁻¹ • (Pi.single t d - Ψ a) := ⟨_, rfl⟩
  have hΨ' : ∀ u, gammaStep Ψ Q a t d u = Ψ u + ⟪e, u⟫ • βn := by
    intro u
    rw [gammaStep_apply, ← hb, ← he, ← hβn]
  rw [← hb]
  -- the direction is orthogonal to the generators of `K`
  have hPK : ∀ g ∈ Klist A w t k r, ⟪g, PK A w t k r (EuclideanSpace.single cc 1)⟫ = 0 := by
    intro g hg
    rw [real_inner_comm]
    exact inner_projOut_mem hg _
  have haS : ∀ x ∈ S, ⟪a, x⟫ = 0 := by
    intro x hx
    rw [had, hd]
    exact h.kS t ht k _ hPK x hx
  have hlift_a : lift A w i r (Ψ a) = a - b := by rw [hb]; exact h.lift_of_orthS haS
  have hlift_β : lift A w i r βn = e := by
    rw [hβn, lift_smul, lift_sub, lift_single, ← had, hlift_a, he]
    congr 1
    abel
  have he_ker : ∀ y, Q y = 0 → ⟪e, y⟫ = 0 := by
    intro y hy
    rw [he, real_inner_smul_left, hb, h.inner_Q_of_ker a hy, mul_zero]
  have hb_ker : ∀ y, Q y = 0 → ⟪b, y⟫ = 0 := by
    intro y hy
    rw [hb]
    exact h.inner_Q_of_ker a hy
  have heb : ⟪e, b⟫ • e = b := by rw [he]; exact normalize_inner_smul b
  have he_mem : e ∈ Submodule.span ℝ {b} := by
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)
  have hab : a - b ∈ N := by
    rw [← hlift_a]
    exact h.liftN a
  have hlift' : ∀ u, lift A w i r (gammaStep Ψ Q a t d u) = lift A w i r (Ψ u) + ⟪e, u⟫ • e := by
    intro u
    rw [hΨ', lift_add, lift_smul, hlift_β]
  constructor
  · exact h.hQ.step a
  · exact h.hQ.Qstep_pistep h.Qπ a x
  · -- the kernel
    intro y
    rw [h.hQ.ker_step h.ker a y]
    have hsub : N ⊔ S ⊔ Submodule.span ℝ {a} = N ⊔ Submodule.span ℝ {b} ⊔ S := by
      refine le_antisymm (sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right) ?_)
        (sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) (le_sup_right.trans le_sup_left))
      · rw [Submodule.span_singleton_le_iff_mem]
        have e1 : a = (a - b) + b := by abel
        rw [e1]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left hab))
          (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)))
      · rw [Submodule.span_singleton_le_iff_mem]
        have e1 : b = a - (a - b) := by abel
        rw [e1]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self a))
          (Submodule.mem_sup_left (Submodule.mem_sup_left hab))
    rw [hsub]
  · -- orthogonality of the two parts
    intro x hx y hy
    obtain ⟨ν, hν, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [inner_add_left, h.orth ν hν y hy, real_inner_smul_left, hb_ker y (h.Q_of_memS hy)]
    ring
  · intro u
    rw [hlift']
    exact Submodule.add_mem _ (Submodule.mem_sup_left (h.liftN u))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ he_mem))
  · intro u x hx
    obtain ⟨ν, hν, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have h1 : ⟪u - lift A w i r (Ψ u), ν⟫ = 0 := h.liftO u ν hν
    have h2 : ⟪e, ν⟫ = 0 := he_ker ν (h.Q_of_memN hν)
    have h3 : ⟪lift A w i r (Ψ u), b⟫ = 0 := by
      rw [real_inner_comm]
      exact hb_ker _ (h.Q_of_memN (h.liftN u))
    have h4 : ⟪e, u⟫ * ⟪e, b⟫ = ⟪u, b⟫ := by
      have h5 := congrArg (fun z => ⟪u, z⟫) heb
      simp only [real_inner_smul_right] at h5
      rw [real_inner_comm u e, mul_comm]
      exact h5
    have h6 : ⟪u - lift A w i r (Ψ u) - ⟪e, u⟫ • e, ν⟫ = 0 := by
      rw [inner_sub_left, h1, real_inner_smul_left, h2]
      ring
    have h7 : ⟪u - lift A w i r (Ψ u) - ⟪e, u⟫ • e, b⟫ = 0 := by
      rw [inner_sub_left, inner_sub_left, h3, real_inner_smul_left, h4]
      ring
    have e1 : u - (lift A w i r (Ψ u) + ⟪e, u⟫ • e) = (u - lift A w i r (Ψ u)) - ⟪e, u⟫ • e := by
      abel
    rw [hlift', e1, inner_add_right, h6, real_inner_smul_right, h7]
    ring
  · -- tangential coefficients
    intro u a' l
    rw [hΨ', Pi.add_apply, Pi.smul_apply, ← blkL_apply l (Ψ u a' + _), map_add, map_smul,
      blkL_apply, blkL_apply, inner_add_right, h.tang u a' l, real_inner_smul_right, hβn,
      Pi.smul_apply, ← blkL_apply l (‖b‖⁻¹ • _), map_smul, blkL_apply, real_inner_smul_right,
      Pi.sub_apply, blk_sub, inner_sub_right, h.tang a a' l]
    have h1 : ⟪blk (A.query a' (w, r)) l, blk ((Pi.single t d : Cf n q) a') l⟫ = 0 := by
      by_cases hat : a' = t
      · rw [hat, Pi.single_eq_same, hd]
        unfold freshDir
        by_cases hl : l = k
        · rw [hl, blk_emb_self]
          exact hPK _ (Kgen_mem_Klist A w t k (Sum.inl t) r |> fun hm => by
            have e2 : Kgen A w t k (Sum.inl t) r = blk (A.query t (w, r)) k := by
              simp only [Kgen, le_refl, if_true]
            rw [← e2]
            exact hm)
        · rw [blk_emb_ne hl, inner_zero_right]
      · rw [Pi.single_eq_of_ne hat]
        have e2 : blk (0 : Point (dn n)) l = 0 := by
          rw [← blkL_apply, map_zero]
        rw [e2, inner_zero_right]
    rw [h1]
    ring
  · -- support
    intro u a' ha'
    have hat : a' ≠ t := fun e1 => by
      rw [e1] at ha'
      omega
    rw [hΨ', Pi.add_apply, Pi.smul_apply, h.supp u a' ha', hβn, Pi.smul_apply, Pi.sub_apply,
      Pi.single_eq_of_ne hat, h.supp a a' ha']
    simp
  · -- the seen part does not change
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (x - ⟪π, a⟫) / ‖b‖ ^ 2 := ⟨_, rfl⟩
    have hπ' : pistep π Q a x = π + m • b := by rw [pistep, ← hb, ← hm]
    have h1 : ⟪e, π⟫ = 0 := he_ker π h.Qπ
    have h2 : lift A w i r (Ψ b) = 0 := by rw [hb]; exact h.lift_Q a
    have h3 : lift A w i r (gammaStep Ψ Q a t d (π + m • b)) = lift A w i r (Ψ π) + m • b := by
      rw [hlift', map_add, map_smul, lift_add, lift_smul, h2, smul_zero, add_zero, inner_add_right,
        h1, zero_add, real_inner_smul_right, mul_smul, heb]
    rw [hπ', h3]
    have e1 : π + m • b - (lift A w i r (Ψ π) + m • b) = π - lift A w i r (Ψ π) := by abel
    rw [e1]
    exact h.seen
  · exact h.kS

/-- **A seen step.** -/
theorem seen_step (h : LInv A w i c r s2 Ψ π Q N S) (a : Coef n) (x : ℝ)
    (hKQ : ∀ a' : Fin q, (a' : ℕ) < c → ∀ (k : Lvl n) (v : Point n),
      (∀ g ∈ Klist A w a' k r, ⟪g, v⟫ = 0) →
        Q (fderiv ℝ (featLevel i) (A.query a' (w, r)) (emb k v)) = 0) :
    LInv A w i c r (s2 + (x - ⟪π, a⟫) ^ 2 / ‖Q a‖ ^ 2) Ψ (pistep π Q a x) (Qstep Q a) N
      (S ⊔ Submodule.span ℝ {Q a}) := by
  obtain ⟨b, hb⟩ : ∃ b : Coef n, b = Q a := ⟨_, rfl⟩
  rw [← hb]
  have hb_ker : ∀ y, Q y = 0 → ⟪b, y⟫ = 0 := by
    intro y hy
    rw [hb]
    exact h.inner_Q_of_ker a hy
  have hab : a - b ∈ N ⊔ S := by
    rw [← h.ker, hb, map_sub, h.hQ.idem, sub_self]
  constructor
  · exact h.hQ.step a
  · exact h.hQ.Qstep_pistep h.Qπ a x
  · intro y
    rw [h.hQ.ker_step h.ker a y]
    have hsub : N ⊔ S ⊔ Submodule.span ℝ {a} = N ⊔ (S ⊔ Submodule.span ℝ {b}) := by
      rw [← sup_assoc]
      refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
      · rw [Submodule.span_singleton_le_iff_mem]
        have e1 : a = (a - b) + b := by abel
        rw [e1]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hab)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))
      · rw [Submodule.span_singleton_le_iff_mem]
        have e1 : b = a - (a - b) := by abel
        rw [e1]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self a))
          (Submodule.mem_sup_left hab)
    rw [hsub]
  · intro ν hν y hy
    obtain ⟨ρ, hρ, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [inner_add_right, h.orth ν hν ρ hρ, real_inner_smul_right, real_inner_comm,
      hb_ker ν (h.Q_of_memN hν)]
    ring
  · exact h.liftN
  · exact h.liftO
  · exact h.tang
  · exact h.supp
  · -- the energy of the seen part
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (x - ⟪π, a⟫) / ‖b‖ ^ 2 := ⟨_, rfl⟩
    have hπ' : pistep π Q a x = π + m • b := by rw [pistep, ← hb, ← hm]
    have h2 : lift A w i r (Ψ b) = 0 := by rw [hb]; exact h.lift_Q a
    obtain ⟨σ, hσ⟩ : ∃ σ : Coef n, σ = π - lift A w i r (Ψ π) := ⟨_, rfl⟩
    have hσb : ⟪σ, b⟫ = 0 := by
      rw [real_inner_comm]
      refine hb_ker σ ?_
      rw [hσ, map_sub, h.Qπ, h.Q_of_memN (h.liftN π), sub_zero]
    have h3 : π + m • b - lift A w i r (Ψ (π + m • b)) = σ + m • b := by
      rw [map_add, map_smul, lift_add, lift_smul, h2, smul_zero, add_zero, hσ]
      abel
    have h4 : m ^ 2 * ‖b‖ ^ 2 = (x - ⟪π, a⟫) ^ 2 / ‖b‖ ^ 2 := by
      rw [hm]
      by_cases hb0 : ‖b‖ = 0
      · rw [hb0]
        simp
      · field_simp
    rw [hπ', h3, norm_add_sq_real, real_inner_smul_right, hσb, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, h4]
    have h5 := h.seen
    rw [← hσ] at h5
    linarith
  · intro a' ha' k v hv y hy
    obtain ⟨ρ, hρ, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [inner_add_right, h.kS a' ha' k v hv ρ hρ, real_inner_smul_right, real_inner_comm,
      hb_ker _ (hKQ a' ha' k v hv)]
    ring

end LInv

end SampQueryLB.Dev.Energy

end

-- ==================== P2M.SampQueryLB.Energy.Replay ====================

section

/-!
# The replay of a run from its replies

Zhou, Suzuki, arXiv:2611.05813, Lemma 5.1 and Proposition 5.2 (pp. 35–38).

For a seed `w` and a vector of replies `r`, the replay performs the instructions of all rounds
with the measured values read from `r`: the value of round `t` is `(r t).1` and the derivative
along `d` is `⟨(r t).2, d⟩`. Its state is `(s₂, Ψ, π, Q)`. It depends on `(w, r)` only, so the
coefficients `B_t` of Theorem 6 are functions of the seed and the replies.

The invariant `LInv` holds along the replay for every `(w, r)` (`replay_all`). The step from one
round to the next uses Fact 6: a derivative representer of round `t` along a direction orthogonal
to `K_{t,k}` is orthogonal to the seen subspace (`kS_round`).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal ContDiff

namespace SampQueryLB.Dev.Energy

open SampQueryLB.WarmSLC OAI.LogConcaveSampling SampQueryLB.Dev.Gauss SampQueryLB.Dev.Tensor

/-! ## Linear algebra -/

section LA

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma inner_span_right {x : F} {t : Set F} (h : ∀ y ∈ t, ⟪x, y⟫ = 0) :
    ∀ y ∈ Submodule.span ℝ t, ⟪x, y⟫ = 0 := by
  have hle : Submodule.span ℝ t ≤ LinearMap.ker ((innerSL ℝ x : F →L[ℝ] ℝ) : F →ₗ[ℝ] ℝ) :=
    Submodule.span_le.2 fun y hy => LinearMap.mem_ker.2 (show (innerSL ℝ x) y = 0 from h y hy)
  intro y hy
  exact LinearMap.mem_ker.1 (hle hy)

lemma inner_span_left {y : F} {s : Set F} (h : ∀ x ∈ s, ⟪x, y⟫ = 0) :
    ∀ x ∈ Submodule.span ℝ s, ⟪x, y⟫ = 0 := by
  intro x hx
  rw [real_inner_comm]
  exact inner_span_right (fun z hz => by rw [real_inner_comm]; exact h z hz) x hx

lemma inner_span_span {s t : Set F} (h : ∀ x ∈ s, ∀ y ∈ t, ⟪x, y⟫ = 0) :
    ∀ x ∈ Submodule.span ℝ s, ∀ y ∈ Submodule.span ℝ t, ⟪x, y⟫ = 0 := by
  intro x hx y hy
  exact inner_span_left (fun x' hx' => inner_span_right (h x' hx') y hy) x hx

/-- `projOut` fixes the vectors orthogonal to the list. -/
lemma projOut_eq_self {us : List F} {v : F} (h : ∀ u ∈ us, ⟪u, v⟫ = 0) : projOut us v = v := by
  have h1 : v - projOut us v ∈ Submodule.span ℝ {u | u ∈ us} := sub_projOut_mem us v
  have h2 : ⟪v - projOut us v, v - projOut us v⟫ = 0 := by
    refine inner_span_left (y := v - projOut us v) (fun u hu => ?_) _ h1
    rw [inner_sub_right, h u hu, real_inner_comm, inner_projOut_mem hu v, sub_zero]
  have h3 := inner_self_eq_zero.1 h2
  exact (sub_eq_zero.1 h3).symm

end LA

variable {n : ℕ} {O : Type} [MeasurableSpace O] {q : ℕ}

/-! ## The replay -/

/-- The core of a state: the energy of the seen part, the coefficient operator, the determined
part and the projection. -/
abbrev CoreSt (n q : ℕ) := ℝ × (Coef n →L[ℝ] Cf n q) × Coef n × (Coef n →L[ℝ] Coef n)

/-- The measured value of an instruction, read from the replies. -/
noncomputable def readVal (A : FieldAlg n O q) (w : O) (r : Replies n q) : Inst n q → ℝ
  | .fresh t k c => ⟪(r t).2, freshDir A w t k c r⟫
  | .value t => (r t).1
  | .seen t k j => ⟪(r t).2, emb k (Kgen A w t k j r)⟫
  | .close _ => 0

/-- The coefficient operator after an instruction: it changes at the fresh steps only. -/
noncomputable def gstep (A : FieldAlg n O q) (w : O) (i : Lvl n) (r : Replies n q) :
    Inst n q → (Coef n →L[ℝ] Cf n q) → (Coef n →L[ℝ] Coef n) → (Coef n →L[ℝ] Cf n q)
  | .fresh t k c, Ψ, Q => gammaStep Ψ Q (fvec A w i (.fresh t k c) r) t (freshDir A w t k c r)
  | .value _, Ψ, _ => Ψ
  | .seen _ _ _, Ψ, _ => Ψ
  | .close _, Ψ, _ => Ψ

/-- One instruction of the replay. -/
noncomputable def cstep (A : FieldAlg n O q) (w : O) (i : Lvl n) (r : Replies n q) (ι : Inst n q)
    (cs : CoreSt n q) : CoreSt n q :=
  (if isSeen ι then
      cs.1 + (readVal A w r ι - ⟪cs.2.2.1, fvec A w i ι r⟫) ^ 2 / ‖cs.2.2.2 (fvec A w i ι r)‖ ^ 2
    else cs.1,
    gstep A w i r ι cs.2.1 cs.2.2.2,
    pistep cs.2.2.1 cs.2.2.2 (fvec A w i ι r) (readVal A w r ι),
    Qstep cs.2.2.2 (fvec A w i ι r))

/-- The replay of a list of instructions. -/
noncomputable def replay (A : FieldAlg n O q) (w : O) (i : Lvl n) (r : Replies n q)
    (steps : List (Inst n q)) (cs : CoreSt n q) : CoreSt n q :=
  steps.foldl (fun cs ι => cstep A w i r ι cs) cs

section Basic

variable (A : FieldAlg n O q) (w : O) (i : Lvl n) (r : Replies n q)

lemma replay_cons (ι : Inst n q) (rest : List (Inst n q)) (cs : CoreSt n q) :
    replay A w i r (ι :: rest) cs = replay A w i r rest (cstep A w i r ι cs) := rfl

lemma replay_append (l₁ l₂ : List (Inst n q)) (cs : CoreSt n q) :
    replay A w i r (l₁ ++ l₂) cs = replay A w i r l₂ (replay A w i r l₁ cs) := by
  unfold replay
  rw [List.foldl_append]

lemma cstep_Q (ι : Inst n q) (cs : CoreSt n q) :
    (cstep A w i r ι cs).2.2.2 = Qstep cs.2.2.2 (fvec A w i ι r) := rfl

lemma cstep_fresh (t : Fin q) (k : Lvl n) (c : Fin n) (cs : CoreSt n q) :
    cstep A w i r (Inst.fresh t k c) cs =
      (cs.1, gammaStep cs.2.1 cs.2.2.2 (fvec A w i (Inst.fresh t k c) r) t (freshDir A w t k c r),
        pistep cs.2.2.1 cs.2.2.2 (fvec A w i (Inst.fresh t k c) r)
          (readVal A w r (Inst.fresh t k c)),
        Qstep cs.2.2.2 (fvec A w i (Inst.fresh t k c) r)) := rfl

lemma gstep_of_seen {ι : Inst n q} (h : isSeen ι = true) (Ψ : Coef n →L[ℝ] Cf n q)
    (Q : Coef n →L[ℝ] Coef n) : gstep A w i r ι Ψ Q = Ψ := by
  cases ι with
  | fresh t k c => exact absurd h (by simp [isSeen])
  | value t => rfl
  | seen t k j => rfl
  | close t => exact absurd h (by simp [isSeen])

lemma cstep_of_seen {ι : Inst n q} (h : isSeen ι = true) (cs : CoreSt n q) :
    cstep A w i r ι cs =
      (cs.1 + (readVal A w r ι - ⟪cs.2.2.1, fvec A w i ι r⟫) ^ 2 /
          ‖cs.2.2.2 (fvec A w i ι r)‖ ^ 2,
        cs.2.1, pistep cs.2.2.1 cs.2.2.2 (fvec A w i ι r) (readVal A w r ι),
        Qstep cs.2.2.2 (fvec A w i ι r)) := by
  unfold cstep
  rw [if_pos h, gstep_of_seen A w i r h]

lemma cstep_close (t : Fin q) (cs : CoreSt n q) : cstep A w i r (Inst.close t) cs = cs := by
  have h0 : cs.2.2.2 (0 : Coef n) = 0 := map_zero _
  show (cs.1, cs.2.1, pistep cs.2.2.1 cs.2.2.2 0 0, Qstep cs.2.2.2 0) = cs
  rw [pistep_of_eq_zero _ _ h0, Qstep_of_eq_zero _ h0]

lemma replay_Q : ∀ (steps : List (Inst n q)) (cs : CoreSt n q),
    (replay A w i r steps cs).2.2.2 =
      (steps.map fun ι => fvec A w i ι r).foldl Qstep cs.2.2.2 := by
  intro steps
  induction steps with
  | nil => intro cs; rfl
  | cons ι rest ih =>
    intro cs
    rw [replay_cons, ih]
    rfl

end Basic

/-! ## The instructions of a round -/

/-- The fresh instructions of round `t`. -/
noncomputable def freshSteps (i : Lvl n) (t : Fin q) : List (Inst n q) :=
  (lvls n i).flatMap fun k => (List.finRange n).map fun c => Inst.fresh t k c

/-- The seen instructions of round `t`. -/
noncomputable def seenSteps (i : Lvl n) (t : Fin q) : List (Inst n q) :=
  Inst.value t :: (lvls n i).flatMap fun k => (kIdx q).map fun j => Inst.seen t k j

lemma measSteps_eq (i : Lvl n) (t : Fin q) : measSteps i t = freshSteps i t ++ seenSteps i t := by
  unfold measSteps freshSteps seenSteps
  rw [List.append_assoc]
  rfl

lemma roundSteps_eq' (i : Lvl n) (t : Fin q) :
    roundSteps i t = freshSteps i t ++ seenSteps i t ++ [Inst.close t] := by
  rw [roundSteps_eq, measSteps_eq]

lemma mem_freshSteps {i : Lvl n} {t : Fin q} {ι : Inst n q} (h : ι ∈ freshSteps i t) :
    ∃ k c, ι = Inst.fresh t k c := by
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 h
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hk
  exact ⟨k, c, rfl⟩

lemma fresh_mem_freshSteps {i : Lvl n} (t : Fin q) {k : Lvl n} (hk : i ≤ k) (c : Fin n) :
    Inst.fresh t k c ∈ freshSteps i t :=
  List.mem_flatMap.2 ⟨k, mem_lvls.2 hk, List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩⟩

lemma mem_seenSteps {i : Lvl n} {t : Fin q} {ι : Inst n q} (h : ι ∈ seenSteps i t) :
    ι = Inst.value t ∨ ∃ k j, ι = Inst.seen t k j := by
  rcases List.mem_cons.1 h with h | h
  · exact Or.inl h
  · obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 h
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hk
    exact Or.inr ⟨k, j, rfl⟩

lemma isSeen_of_mem_seenSteps {i : Lvl n} {t : Fin q} {ι : Inst n q} (h : ι ∈ seenSteps i t) :
    isSeen ι = true := by
  rcases mem_seenSteps h with rfl | ⟨k, j, rfl⟩
  · rfl
  · rfl

/-! ## The generators of `K_{t,k}` -/

section Gen

variable (A : FieldAlg n O q) (w : O) (r : Replies n q)

lemma Kgen_inl (t : Fin q) (k : Lvl n) (a : Fin q) :
    Kgen A w t k (Sum.inl a) r = if a ≤ t then blk (A.query a (w, r)) k else 0 := rfl

lemma Kgen_inr (t : Fin q) (k : Lvl n) (a : Fin q) :
    Kgen A w t k (Sum.inr a) r = if a < t then blk (r a).2 k else 0 := rfl

/-- The spaces `K_{a,k}` increase with the round. -/
lemma orth_Klist_mono {a t : Fin q} (hat : a ≤ t) {k : Lvl n} {v : Point n}
    (hv : ∀ g ∈ Klist A w t k r, ⟪g, v⟫ = 0) : ∀ g ∈ Klist A w a k r, ⟪g, v⟫ = 0 := by
  intro g hg
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hg
  rcases j with a' | a'
  · by_cases h : a' ≤ a
    · have e : Kgen A w a k (Sum.inl a') r = Kgen A w t k (Sum.inl a') r := by
        rw [Kgen_inl, Kgen_inl, if_pos h, if_pos (h.trans hat)]
      rw [e]
      exact hv _ (Kgen_mem_Klist A w t k _ r)
    · rw [Kgen_inl, if_neg h, inner_zero_left]
  · by_cases h : a' < a
    · have e : Kgen A w a k (Sum.inr a') r = Kgen A w t k (Sum.inr a') r := by
        rw [Kgen_inr, Kgen_inr, if_pos h, if_pos (lt_of_lt_of_le h hat)]
      rw [e]
      exact hv _ (Kgen_mem_Klist A w t k _ r)
    · rw [Kgen_inr, if_neg h, inner_zero_left]

lemma inner_query_of_orth {a t : Fin q} (hat : a ≤ t) {k : Lvl n} {v : Point n}
    (hv : ∀ g ∈ Klist A w t k r, ⟪g, v⟫ = 0) : ⟪blk (A.query a (w, r)) k, v⟫ = 0 := by
  have h := hv _ (Kgen_mem_Klist A w t k (Sum.inl a) r)
  rw [Kgen_inl, if_pos hat] at h
  exact h

lemma PK_eq_sum (t : Fin q) (k : Lvl n) (u : Point n) :
    PK A w t k r u = ∑ c, u c • PK A w t k r (EuclideanSpace.single c 1) := by
  conv_lhs => rw [← sum_single u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun c _ => map_smul _ _ _

end Gen

/-! ## The representers of the first rounds -/

/-- The representers of the rounds before `c`. -/
def reprs (A : FieldAlg n O q) (w : O) (i : Lvl n) (r : Replies n q) (c : ℕ) : Set (Coef n) :=
  {x | ∃ a : Fin q, (a : ℕ) < c ∧ (x = featLevel i (A.query a (w, r)) ∨
    ∃ u, x = fderiv ℝ (featLevel i) (A.query a (w, r)) u)}

section Rounds

variable (A : FieldAlg n O q) (w : O) (i : Lvl n) (r : Replies n q)

lemma fvec_mem_reprs {t : Fin q} {ι : Inst n q} (h : ι ∈ measSteps i t) :
    fvec A w i ι r ∈ reprs A w i r (t + 1) := by
  rw [measSteps_eq] at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨k, c, rfl⟩ := mem_freshSteps h
    exact ⟨t, Nat.lt_succ_self _, Or.inr ⟨_, rfl⟩⟩
  · rcases mem_seenSteps h with rfl | ⟨k, j, rfl⟩
    · exact ⟨t, Nat.lt_succ_self _, Or.inl rfl⟩
    · exact ⟨t, Nat.lt_succ_self _, Or.inr ⟨_, rfl⟩⟩

/-- **Fact 6 for a new round.** A derivative representer of round `t` along a direction of block
`k` orthogonal to `K_{t,k}` is orthogonal to the seen subspace. -/
theorem kS_round {t : Fin q} {s2 : ℝ} {Ψ : Coef n →L[ℝ] Cf n q} {π : Coef n}
    {Q : Coef n →L[ℝ] Coef n} {N S : Submodule ℝ (Coef n)}
    (h : LInv A w i t r s2 Ψ π Q N S)
    (hker : ∀ y, Q y = 0 ↔ y ∈ Submodule.span ℝ (reprs A w i r t)) (k : Lvl n) (v : Point n)
    (hv : ∀ g ∈ Klist A w t k r, ⟪g, v⟫ = 0) :
    ∀ x ∈ S, ⟪fderiv ℝ (featLevel i) (A.query t (w, r)) (emb k v), x⟫ = 0 := by
  obtain ⟨gL, hgL⟩ : ∃ gL : Set (Coef n), gL = {x | ∃ a : Fin q, (a : ℕ) < t ∧ ∃ u : Point n,
      (∀ g ∈ Klist A w t k r, ⟪g, u⟫ = 0) ∧
        x = fderiv ℝ (featLevel i) (A.query a (w, r)) (emb k u)} := ⟨_, rfl⟩
  obtain ⟨gR, hgR⟩ : ∃ gR : Set (Coef n), gR = {x | ∃ a : Fin q, (a : ℕ) < t ∧
      (x = featLevel i (A.query a (w, r)) ∨ ∃ w' : Point (dn n),
        (∀ u : Point n, (∀ g ∈ Klist A w t k r, ⟪g, u⟫ = 0) → ⟪blk w' k, u⟫ = 0) ∧
          x = fderiv ℝ (featLevel i) (A.query a (w, r)) w')} := ⟨_, rfl⟩
  have hsupp : ∀ u : Point n, ∀ l, l ≠ k → blk (emb k u) l = 0 := fun u l hl => blk_emb_ne hl u
  -- a tangential derivative along block `k` is orthogonal to the generators of the right part
  have hgen : ∀ b : Fin q, b ≤ t → ∀ u : Point n, (∀ g ∈ Klist A w t k r, ⟪g, u⟫ = 0) →
      ∀ y ∈ gR, ⟪fderiv ℝ (featLevel i) (A.query b (w, r)) (emb k u), y⟫ = 0 := by
    intro b hb u hu y hy
    rw [hgR] at hy
    obtain ⟨a, ha, hya | ⟨w', hw', hya⟩⟩ := hy
    · rw [hya, real_inner_comm]
      refine inner_featLevel_fderiv_eq_zero i k (hsupp u) ?_ ?_
      · rw [blk_emb_self]
        exact inner_query_of_orth A w r hb hu
      · rw [blk_emb_self]
        exact inner_query_of_orth A w r (Fin.le_def.2 ha.le) hu
    · rw [hya, real_inner_comm]
      refine inner_fderiv_fderiv_eq_zero i k (hsupp u) ?_ ?_ ?_
      · rw [blk_emb_self]
        exact inner_query_of_orth A w r hb hu
      · rw [blk_emb_self]
        exact inner_query_of_orth A w r (Fin.le_def.2 ha.le) hu
      · rw [blk_emb_self]
        exact hw' u hu
  -- the kernel of `Q` is the sum of the two parts
  have hEq : Submodule.span ℝ (reprs A w i r t) =
      Submodule.span ℝ gL ⊔ Submodule.span ℝ gR := by
    refine le_antisymm (Submodule.span_le.2 ?_)
      (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
    · rintro x ⟨a, ha, hx | ⟨u₀, hx⟩⟩
      · refine Submodule.mem_sup_right (Submodule.subset_span ?_)
        rw [hgR]
        exact ⟨a, ha, Or.inl hx⟩
      · obtain ⟨u₁, hu₁⟩ : ∃ u₁ : Point n, u₁ = PK A w t k r (blk u₀ k) := ⟨_, rfl⟩
        have e : u₀ = emb k u₁ + (u₀ - emb k u₁) := by abel
        rw [hx, e, map_add]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ?_))
          (Submodule.mem_sup_right (Submodule.subset_span ?_))
        · rw [hgL]
          refine ⟨a, ha, u₁, fun g hg => ?_, rfl⟩
          rw [hu₁, real_inner_comm]
          exact inner_projOut_mem hg _
        · rw [hgR]
          refine ⟨a, ha, Or.inr ⟨u₀ - emb k u₁, fun u hu => ?_, rfl⟩⟩
          rw [blk_sub, blk_emb_self, hu₁]
          exact inner_span_left (fun g hg => hu g hg) _
            (sub_projOut_mem (Klist A w t k r) (blk u₀ k))
    · intro x hx
      rw [hgL] at hx
      obtain ⟨a, ha, u, _, rfl⟩ := hx
      exact Submodule.subset_span ⟨a, ha, Or.inr ⟨_, rfl⟩⟩
    · intro x hx
      rw [hgR] at hx
      obtain ⟨a, ha, rfl | ⟨w', _, rfl⟩⟩ := hx
      · exact Submodule.subset_span ⟨a, ha, Or.inl rfl⟩
      · exact Submodule.subset_span ⟨a, ha, Or.inr ⟨_, rfl⟩⟩
  have hkerLR : ∀ y, Q y = 0 ↔ y ∈ Submodule.span ℝ gL ⊔ Submodule.span ℝ gR := by
    intro y
    rw [hker y, hEq]
  have hLR : ∀ x ∈ Submodule.span ℝ gL, ∀ y ∈ Submodule.span ℝ gR, ⟪x, y⟫ = 0 := by
    refine inner_span_span fun x hx y hy => ?_
    rw [hgL] at hx
    obtain ⟨a, ha, u, hu, rfl⟩ := hx
    exact hgen a (Fin.le_def.2 ha.le) u hu y hy
  have hfR : ∀ y ∈ Submodule.span ℝ gR,
      ⟪fderiv ℝ (featLevel i) (A.query t (w, r)) (emb k v), y⟫ = 0 :=
    inner_span_right fun y hy => hgen t le_rfl v hv y hy
  have hfL := sub_proj_mem_left h.hQ hkerLR hLR hfR
  have hLS : ∀ x ∈ S, ∀ l ∈ Submodule.span ℝ gL, ⟪l, x⟫ = 0 := by
    intro x hx
    refine inner_span_left fun l hl => ?_
    rw [hgL] at hl
    obtain ⟨a, ha, u, hu, rfl⟩ := hl
    exact h.kS a ha k u (orth_Klist_mono A w r (Fin.le_def.2 ha.le) hu) x hx
  intro x hx
  obtain ⟨f, hf⟩ : ∃ f : Coef n, f = fderiv ℝ (featLevel i) (A.query t (w, r)) (emb k v) :=
    ⟨_, rfl⟩
  rw [← hf] at hfL ⊢
  have e : f = (f - Q f) + Q f := by abel
  rw [e, inner_add_left, hLS x hx _ hfL, h.inner_Q_of_ker f (h.Q_of_memS hx), add_zero]

/-- The fresh instructions of an opened round keep the invariant. -/
lemma replay_fresh {c : ℕ} (t : Fin q) (ht : (t : ℕ) < c) :
    ∀ (steps : List (Inst n q)), (∀ ι ∈ steps, ∃ k cc, ι = Inst.fresh t k cc) →
      ∀ (cs : CoreSt n q) (N S : Submodule ℝ (Coef n)),
        LInv A w i c r cs.1 cs.2.1 cs.2.2.1 cs.2.2.2 N S →
        ∃ N', LInv A w i c r (replay A w i r steps cs).1 (replay A w i r steps cs).2.1
          (replay A w i r steps cs).2.2.1 (replay A w i r steps cs).2.2.2 N' S := by
  intro steps
  induction steps with
  | nil => intro _ cs N S h; exact ⟨N, h⟩
  | cons ι rest ih =>
    intro hsteps cs N S h
    obtain ⟨k, cc, rfl⟩ := hsteps ι List.mem_cons_self
    rw [replay_cons]
    have h1 := h.fresh t ht k cc (readVal A w r (Inst.fresh t k cc))
    exact ih (fun ι' hι' => hsteps ι' (List.mem_cons_of_mem _ hι'))
      (cstep A w i r (Inst.fresh t k cc) cs) _ S h1

/-- The seen instructions keep the invariant, as long as the fresh representers of the opened
rounds have been measured. -/
lemma replay_seen {c : ℕ} :
    ∀ (steps : List (Inst n q)), (∀ ι ∈ steps, isSeen ι = true) →
      ∀ (cs : CoreSt n q) (N S : Submodule ℝ (Coef n)),
        LInv A w i c r cs.1 cs.2.1 cs.2.2.1 cs.2.2.2 N S →
        (∀ a' : Fin q, (a' : ℕ) < c → ∀ (k : Lvl n) (v : Point n),
          (∀ g ∈ Klist A w a' k r, ⟪g, v⟫ = 0) →
            cs.2.2.2 (fderiv ℝ (featLevel i) (A.query a' (w, r)) (emb k v)) = 0) →
        ∃ S', LInv A w i c r (replay A w i r steps cs).1 (replay A w i r steps cs).2.1
          (replay A w i r steps cs).2.2.1 (replay A w i r steps cs).2.2.2 N S' := by
  intro steps
  induction steps with
  | nil => intro _ cs N S h _; exact ⟨S, h⟩
  | cons ι rest ih =>
    intro hsteps cs N S h hKQ
    have hι := hsteps ι List.mem_cons_self
    rw [replay_cons]
    have h1 := h.seen_step (fvec A w i ι r) (readVal A w r ι) hKQ
    have e := cstep_of_seen A w i r hι cs
    refine ih (fun ι' hι' => hsteps ι' (List.mem_cons_of_mem _ hι')) (cstep A w i r ι cs) N
      (S ⊔ Submodule.span ℝ {cs.2.2.2 (fvec A w i ι r)}) ?_ ?_
    · rw [e]
      exact h1
    · intro a' ha' k v hv
      rw [cstep_Q]
      exact Qstep_of_ker h.hQ _ (hKQ a' ha' k v hv)

/-- The invariant at the start of round `c`. -/
def RInv (A : FieldAlg n O q) (w : O) (i : Lvl n) (r : Replies n q) (c : ℕ)
    (cs : CoreSt n q) : Prop :=
  (∃ N S, LInv A w i c r cs.1 cs.2.1 cs.2.2.1 cs.2.2.2 N S) ∧
    ∀ y, cs.2.2.2 y = 0 ↔ y ∈ Submodule.span ℝ (reprs A w i r c)

/-- **One round of the replay.** -/
theorem replay_round (t : Fin q) (cs : CoreSt n q) (hcs : RInv A w i r t cs) :
    RInv A w i r (t + 1) (replay A w i r (roundSteps i t) cs) := by
  obtain ⟨⟨N, S, h⟩, hker⟩ := hcs
  -- open round `t`
  have h1 : LInv A w i (t + 1) r cs.1 cs.2.1 cs.2.2.1 cs.2.2.2 N S :=
    ⟨h.hQ, h.Qπ, h.ker, h.orth, h.liftN, h.liftO, h.tang,
      fun u a ha => h.supp u a (by omega), h.seen, fun a ha k v hv => by
        by_cases hat : (a : ℕ) < t
        · exact h.kS a hat k v hv
        · obtain rfl : a = t := Fin.ext (by omega)
          exact kS_round A w i r h hker k v hv⟩
  unfold RInv
  rw [roundSteps_eq', replay_append, replay_append]
  obtain ⟨cs1, hcs1⟩ : ∃ cs1, cs1 = replay A w i r (freshSteps i t) cs := ⟨_, rfl⟩
  obtain ⟨cs2, hcs2⟩ : ∃ cs2, cs2 = replay A w i r (seenSteps i t) cs1 := ⟨_, rfl⟩
  rw [← hcs1, ← hcs2]
  have hclose : replay A w i r [Inst.close t] cs2 = cs2 := cstep_close A w i r t cs2
  rw [hclose]
  -- the fresh steps
  obtain ⟨N1, h2⟩ := replay_fresh A w i r t (Nat.lt_succ_self _) (freshSteps i t)
    (fun ι hι => mem_freshSteps hι) cs N S h1
  rw [← hcs1] at h2
  have hQ1 : ∀ y, cs1.2.2.2 y = 0 ↔ y ∈ Submodule.span ℝ (reprs A w i r t) ⊔
      Submodule.span ℝ {u | u ∈ (freshSteps i t).map fun ι => fvec A w i ι r} := by
    rw [hcs1, replay_Q]
    exact ker_foldl _ _ _ h.hQ hker
  have hKQ : ∀ a' : Fin q, (a' : ℕ) < t + 1 → ∀ (k : Lvl n) (v : Point n),
      (∀ g ∈ Klist A w a' k r, ⟪g, v⟫ = 0) →
        cs1.2.2.2 (fderiv ℝ (featLevel i) (A.query a' (w, r)) (emb k v)) = 0 := by
    intro a' ha' k v hv
    rw [hQ1]
    by_cases hat : (a' : ℕ) < t
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨a', hat, Or.inr ⟨_, rfl⟩⟩)
    · obtain rfl : a' = t := Fin.ext (by omega)
      by_cases hk : i ≤ k
      · refine Submodule.mem_sup_right ?_
        have e1 : PK A w a' k r v = v := projOut_eq_self hv
        rw [← e1, PK_eq_sum, map_sum, map_sum]
        refine Submodule.sum_mem _ fun c _ => ?_
        rw [map_smul, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          (List.mem_map.2 ⟨Inst.fresh a' k c, fresh_mem_freshSteps a' hk c, rfl⟩))
      · rw [fderiv_featLevel_emb_lower i (not_le.1 hk)]
        exact Submodule.zero_mem _
  -- the seen steps
  obtain ⟨S2, h3⟩ := replay_seen A w i r (seenSteps i t)
    (fun ι hι => isSeen_of_mem_seenSteps hι) cs1 N1 S h2 hKQ
  rw [← hcs2] at h3
  refine ⟨⟨N1, S2, h3⟩, ?_⟩
  have hQ2 : ∀ y, cs2.2.2.2 y = 0 ↔ y ∈ Submodule.span ℝ (reprs A w i r t) ⊔
      Submodule.span ℝ {a | a ∈ roundVecs A w i t r} := by
    have e : cs2 = replay A w i r (measSteps i t) cs := by
      rw [hcs2, hcs1, measSteps_eq, replay_append]
    rw [e, replay_Q]
    exact ker_foldl _ _ _ h.hQ hker
  have hEq : Submodule.span ℝ (reprs A w i r t) ⊔
      Submodule.span ℝ {a | a ∈ roundVecs A w i t r} =
        Submodule.span ℝ (reprs A w i r (t + 1)) := by
    obtain ⟨hval, hder⟩ := repr_mem_span A w i t r
    refine le_antisymm (sup_le (Submodule.span_mono ?_) (Submodule.span_le.2 ?_))
      (Submodule.span_le.2 ?_)
    · rintro x ⟨a, ha, hx⟩
      exact ⟨a, Nat.lt_succ_of_lt ha, hx⟩
    · intro x hx
      have hx' : x ∈ roundVecs A w i t r := hx
      obtain ⟨ι, hι, rfl⟩ := List.mem_map.1 hx'
      exact Submodule.subset_span (fvec_mem_reprs A w i r hι)
    · rintro x ⟨a, ha, hx⟩
      by_cases hat : (a : ℕ) < t
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, hat, hx⟩)
      · obtain rfl : a = t := Fin.ext (by omega)
        refine Submodule.mem_sup_right ?_
        rcases hx with rfl | ⟨u, rfl⟩
        · exact hval
        · exact hder u
  intro y
  rw [hQ2 y, hEq]

/-- **All rounds of the replay**, for consecutive rounds starting at `c`. -/
theorem replay_rounds : ∀ (ts : List (Fin q)) (c : ℕ),
    (∀ j (hj : j < ts.length), ((ts[j] : Fin q) : ℕ) = c + j) →
      ∀ cs : CoreSt n q, RInv A w i r c cs →
        RInv A w i r (c + ts.length) (replay A w i r (ts.flatMap (roundSteps i)) cs) := by
  intro ts
  induction ts with
  | nil => intro c _ cs h; exact h
  | cons t ts ih =>
    intro c hts cs h
    have ht : (t : ℕ) = c := by
      have h0 := hts 0 (by rw [List.length_cons]; omega)
      simpa using h0
    have hts' : ∀ j (hj : j < ts.length), ((ts[j] : Fin q) : ℕ) = c + 1 + j := by
      intro j hj
      have h0 := hts (j + 1) (by rw [List.length_cons]; omega)
      simp only [List.getElem_cons_succ] at h0
      omega
    subst ht
    rw [List.flatMap_cons, replay_append]
    have h2 := ih ((t : ℕ) + 1) hts' _ (replay_round A w i r t cs h)
    have e : (t : ℕ) + (t :: ts).length = (t : ℕ) + 1 + ts.length := by
      rw [List.length_cons]
      omega
    rw [e]
    exact h2

/-- The initial state of the replay. -/
noncomputable def core0 (n q : ℕ) : CoreSt n q := (0, 0, 0, ContinuousLinearMap.id ℝ (Coef n))

lemma lift_zero : lift A w i r 0 = 0 := by
  unfold lift
  simp

lemma RInv_core0 : RInv A w i r 0 (core0 n q) := by
  have he : reprs A w i r 0 = ∅ :=
    Set.subset_empty_iff.1 fun x ⟨a, ha, _⟩ => absurd ha (Nat.not_lt_zero _)
  refine ⟨⟨⊥, ⊥, ?_⟩, fun y => ?_⟩
  · show LInv A w i 0 r 0 0 0 (ContinuousLinearMap.id ℝ (Coef n)) ⊥ ⊥
    refine ⟨IsOProj.id, map_zero _, fun y => by simp,
      fun x hx y _ => by rw [(Submodule.mem_bot ℝ).1 hx, inner_zero_left], fun u => ?_,
      fun u x hx => by rw [(Submodule.mem_bot ℝ).1 hx, inner_zero_right], fun u a l => ?_,
      fun u a _ => rfl, ?_, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
    · show lift A w i r 0 ∈ (⊥ : Submodule ℝ (Coef n))
      rw [lift_zero]
      exact Submodule.zero_mem _
    · show ⟪blk (A.query a (w, r)) l, blk (0 : Point (dn n)) l⟫ = 0
      rw [← blkL_apply l 0, map_zero, inner_zero_right]
    · show ‖(0 : Coef n) - lift A w i r 0‖ ^ 2 ≤ 0
      rw [lift_zero, sub_zero, norm_zero]
      norm_num
  · show (ContinuousLinearMap.id ℝ (Coef n)) y = 0 ↔ _
    rw [he, Submodule.span_empty]
    exact (Submodule.mem_bot ℝ).symm

/-- **The invariant at the end of the replay**, for every seed and every vector of replies. -/
theorem replay_all : RInv A w i r q (replay A w i r (allSteps i q) (core0 n q)) := by
  have h := replay_rounds A w i r (List.finRange q) 0 (fun j hj => by simp) (core0 n q)
    (RInv_core0 A w i r)
  rw [List.length_finRange, zero_add] at h
  exact h

end Rounds

end SampQueryLB.Dev.Energy

end

-- ==================== P2M.SampQueryLB.Energy.Link ====================

section

/-!
# The run of the machine and the replay of its replies

For the hidden coefficients `ξ`, let `r` be the replies of the field oracle. The run of the
machine and the replay of `r` go through the same determined part `π`, the same projection `Q` and
the same energy `s₂` (`run_core`):

* in round `t` the machine holds the replies of the rounds before `t`, and the measurement
  vectors of round `t` depend only on those (`fvec_congr`);
* the measured values `⟨ξ, a⟩` are the values read from `r` (`inner_fvec_eq_readVal`, by
  Lemma 4.3).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal ContDiff

namespace SampQueryLB.Dev.Energy

open SampQueryLB.WarmSLC OAI.LogConcaveSampling SampQueryLB.Dev.Gauss SampQueryLB.Dev.Tensor

variable {n : ℕ} {O : Type} [MeasurableSpace O] {q : ℕ}

section Local

variable (A : FieldAlg n O q) (w : O) (i : Lvl n)

/-- The measurement vectors of round `t` depend only on the replies of the rounds before `t`. -/
lemma fvec_congr {t : Fin q} {r r' : Replies n q} (h : ∀ a : Fin q, a < t → r a = r' a) :
    ∀ ι ∈ measSteps i t, fvec A w i ι r = fvec A w i ι r' := by
  have hq : ∀ a : Fin q, a ≤ t → A.query a (w, r) = A.query a (w, r') := fun a ha =>
    A.query_nonanticipating a w r r' fun s hs => h s (lt_of_lt_of_le hs ha)
  have hK : ∀ (k : Lvl n) (j : Fin q ⊕ Fin q), Kgen A w t k j r = Kgen A w t k j r' := by
    intro k j
    rcases j with a | a
    · rw [Kgen_inl, Kgen_inl]
      by_cases ha : a ≤ t
      · rw [if_pos ha, if_pos ha, hq a ha]
      · rw [if_neg ha, if_neg ha]
    · rw [Kgen_inr, Kgen_inr]
      by_cases ha : a < t
      · rw [if_pos ha, if_pos ha, h a ha]
      · rw [if_neg ha, if_neg ha]
  have hPK : ∀ k : Lvl n, PK A w t k r = PK A w t k r' := by
    intro k
    have hKl : Klist A w t k r = Klist A w t k r' :=
      congrArg (fun f => (kIdx q).map f) (funext fun j => hK k j)
    unfold PK
    rw [hKl]
  intro ι hι
  rw [measSteps_eq] at hι
  rcases List.mem_append.1 hι with hι | hι
  · obtain ⟨k, c, rfl⟩ := mem_freshSteps hι
    show fderiv ℝ (featLevel i) (A.query t (w, r))
        (emb k (PK A w t k r (EuclideanSpace.single c 1))) =
      fderiv ℝ (featLevel i) (A.query t (w, r'))
        (emb k (PK A w t k r' (EuclideanSpace.single c 1)))
    rw [hq t le_rfl, hPK k]
  · rcases mem_seenSteps hι with rfl | ⟨k, j, rfl⟩
    · show featLevel i (A.query t (w, r)) = featLevel i (A.query t (w, r'))
      rw [hq t le_rfl]
    · show fderiv ℝ (featLevel i) (A.query t (w, r)) (emb k (Kgen A w t k j r)) =
        fderiv ℝ (featLevel i) (A.query t (w, r')) (emb k (Kgen A w t k j r'))
      rw [hq t le_rfl, hK k j]

/-- The measured values are the values read from the replies of the oracle. -/
lemma inner_fvec_eq_readVal (ξ : Coef n) {r : Replies n q}
    (hfix : ∀ t, r t = replyOf i ξ (A.query t (w, r))) (ι : Inst n q) :
    ⟪ξ, fvec A w i ι r⟫ = readVal A w r ι := by
  have h1 : ∀ t, (r t).1 = field ξ i (A.query t (w, r)) := fun t => congrArg Prod.fst (hfix t)
  have h2 : ∀ t, (r t).2 = gradient (field ξ i) (A.query t (w, r)) := fun t =>
    congrArg Prod.snd (hfix t)
  cases ι with
  | fresh t k c =>
    show ⟪ξ, fderiv ℝ (featLevel i) (A.query t (w, r)) (freshDir A w t k c r)⟫ =
      ⟪(r t).2, freshDir A w t k c r⟫
    rw [h2 t, inner_gradient_field]
  | value t =>
    show ⟪ξ, featLevel i (A.query t (w, r))⟫ = (r t).1
    rw [h1 t]
    rfl
  | seen t k j =>
    show ⟪ξ, fderiv ℝ (featLevel i) (A.query t (w, r)) (emb k (Kgen A w t k j r))⟫ =
      ⟪(r t).2, emb k (Kgen A w t k j r)⟫
    rw [h2 t, inner_gradient_field]
  | close t =>
    show ⟪ξ, (0 : Coef n)⟫ = 0
    exact inner_zero_right _

/-- The replies of the oracle are a fixed point of one round. -/
lemma replies_fixed (ξ : Coef n) (t : Fin q) :
    A.replies (field ξ i) w t = replyOf i ξ (A.query t (w, A.replies (field ξ i) w)) := by
  have hT : Machine.Tinv ξ (((0, 0, ()), 0, ContinuousLinearMap.id ℝ (Coef n)) :
      (Replies n q × ℝ × Unit) × Coef n × (Coef n →L[ℝ] Coef n)) :=
    ⟨IsOProj.id, by simp⟩
  obtain ⟨_, h2, _⟩ := run_rounds A w i (fun _ _ _ _ _ => ()) ξ (List.finRange q)
    (List.pairwise_lt_finRange q) _ hT
  have h3 := h2 t (List.mem_finRange t)
  have hrep := run_replies A w i (fun _ _ _ _ _ => ()) ξ 0 ()
  rw [← allSteps, hrep] at h3
  exact h3

end Local

section Rel

variable {X : Type*} (A : FieldAlg n O q) (w : O) (i : Lvl n)
  (xaux : Inst n q → Replies n q × ℝ × X → Coef n → (Coef n →L[ℝ] Coef n) → ℝ → X)

/-- A state of the machine and a state of the replay with the same energy, determined part and
projection. -/
def Rel (s : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n)) (cs : CoreSt n q) : Prop :=
  s.1.2.1 = cs.1 ∧ s.2.1 = cs.2.2.1 ∧ s.2.2 = cs.2.2.2

lemma step_rel (ξ : Coef n) (r : Replies n q) (ι : Inst n q)
    {s : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n)} {cs : CoreSt n q}
    (hv : fvec A w i ι s.1.1 = fvec A w i ι r) (hx : ⟪ξ, fvec A w i ι r⟫ = readVal A w r ι)
    (h : Rel s cs) :
    Rel ((fieldMachine A w i xaux).step ι ⟪ξ, (fieldMachine A w i xaux).vec ι s.1⟫ s)
      (cstep A w i r ι cs) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · show (if isSeen ι then s.1.2.1 + (⟪ξ, fvec A w i ι s.1.1⟫ - ⟪s.2.1, fvec A w i ι s.1.1⟫) ^ 2 /
        ‖s.2.2 (fvec A w i ι s.1.1)‖ ^ 2 else s.1.2.1) =
      (if isSeen ι then cs.1 + (readVal A w r ι - ⟪cs.2.2.1, fvec A w i ι r⟫) ^ 2 /
        ‖cs.2.2.2 (fvec A w i ι r)‖ ^ 2 else cs.1)
    rw [hv, hx, h1, h2, h3]
  · show pistep s.2.1 s.2.2 (fvec A w i ι s.1.1) ⟪ξ, fvec A w i ι s.1.1⟫ =
      pistep cs.2.2.1 cs.2.2.2 (fvec A w i ι r) (readVal A w r ι)
    rw [hv, hx, h2, h3]
  · show Qstep s.2.2 (fvec A w i ι s.1.1) = Qstep cs.2.2.2 (fvec A w i ι r)
    rw [hv, h3]

lemma run_meas_rel (ξ : Coef n) (r : Replies n q) :
    ∀ (steps : List (Inst n q)), (∀ ι ∈ steps, isClose ι = false) →
      (∀ ι ∈ steps, ⟪ξ, fvec A w i ι r⟫ = readVal A w r ι) →
      ∀ (s : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n)) (cs : CoreSt n q),
        (∀ ι ∈ steps, fvec A w i ι s.1.1 = fvec A w i ι r) → Rel s cs →
        Rel ((fieldMachine A w i xaux).run ξ steps s) (replay A w i r steps cs) := by
  intro steps
  induction steps with
  | nil => intro _ _ s cs _ h; exact h
  | cons ι rest ih =>
    intro hcl hval s cs hvec h
    have hι : isClose ι = false := hcl ι List.mem_cons_self
    have h1 := step_rel A w i xaux ξ r ι (hvec ι List.mem_cons_self)
      (hval ι List.mem_cons_self) h
    have hr : ((fieldMachine A w i xaux).step ι
        ⟪ξ, (fieldMachine A w i xaux).vec ι s.1⟫ s).1.1 = s.1.1 := by
      rw [step_r, rAux_of_not_close A w i hι]
    refine ih (fun ι' hι' => hcl ι' (List.mem_cons_of_mem _ hι'))
      (fun ι' hι' => hval ι' (List.mem_cons_of_mem _ hι')) _ _ (fun ι' hι' => ?_) h1
    rw [hr]
    exact hvec ι' (List.mem_cons_of_mem _ hι')

/-- **One round.** -/
lemma run_round_rel (ξ : Coef n) {r : Replies n q}
    (hfix : ∀ t, r t = replyOf i ξ (A.query t (w, r))) (t : Fin q)
    {s : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n)} {cs : CoreSt n q}
    (hT : Machine.Tinv ξ s) (hag : ∀ a : Fin q, a < t → s.1.1 a = r a) (hrel : Rel s cs) :
    (∀ a : Fin q, a ≤ t → ((fieldMachine A w i xaux).run ξ (roundSteps i t) s).1.1 a = r a) ∧
      Rel ((fieldMachine A w i xaux).run ξ (roundSteps i t) s)
        (replay A w i r (roundSteps i t) cs) ∧
      Machine.Tinv ξ ((fieldMachine A w i xaux).run ξ (roundSteps i t) s) := by
  obtain ⟨hr, hT'⟩ := run_round A w i xaux ξ t hT
  refine ⟨?_, ?_, hT'⟩
  · intro a ha
    rw [hr]
    rcases eq_or_lt_of_le ha with hat | hlt
    · rw [hat, Function.update_self, hfix t]
      congr 1
      exact A.query_nonanticipating t w _ _ fun b hb => hag b hb
    · rw [Function.update_of_ne (ne_of_lt hlt)]
      exact hag a hlt
  · rw [roundSteps_eq, Machine.run_append, replay_append]
    have h1 := run_meas_rel A w i xaux ξ r (measSteps i t)
      (fun ι hι => not_close_of_mem_measSteps hι)
      (fun ι _ => inner_fvec_eq_readVal A w i ξ hfix ι) s cs
      (fun ι hι => fvec_congr A w i hag ι hι) hrel
    obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = (fieldMachine A w i xaux).run ξ (measSteps i t) s := ⟨_, rfl⟩
    rw [← hs₁] at h1 ⊢
    obtain ⟨e1, e2, e3⟩ := h1
    have hc : replay A w i r [Inst.close t] (replay A w i r (measSteps i t) cs) =
        replay A w i r (measSteps i t) cs := cstep_close A w i r t _
    rw [hc]
    have h0 : s₁.2.2 (0 : Coef n) = 0 := map_zero _
    refine ⟨e1, ?_, ?_⟩
    · show pistep s₁.2.1 s₁.2.2 0 _ = _
      rw [pistep_of_eq_zero _ _ h0]
      exact e2
    · show Qstep s₁.2.2 0 = _
      rw [Qstep_of_eq_zero _ h0]
      exact e3

/-- **All rounds**, for consecutive rounds starting at `c`. -/
theorem run_rounds_rel (ξ : Coef n) {r : Replies n q}
    (hfix : ∀ t, r t = replyOf i ξ (A.query t (w, r))) :
    ∀ (ts : List (Fin q)) (c : ℕ), (∀ j (hj : j < ts.length), ((ts[j] : Fin q) : ℕ) = c + j) →
      ∀ (s : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n)) (cs : CoreSt n q),
        Machine.Tinv ξ s → (∀ a : Fin q, (a : ℕ) < c → s.1.1 a = r a) → Rel s cs →
        Rel ((fieldMachine A w i xaux).run ξ (ts.flatMap (roundSteps i)) s)
          (replay A w i r (ts.flatMap (roundSteps i)) cs) := by
  intro ts
  induction ts with
  | nil => intro c _ s cs _ _ h; exact h
  | cons t ts ih =>
    intro c hts s cs hT hag hrel
    have ht : (t : ℕ) = c := by
      have h0 := hts 0 (by rw [List.length_cons]; omega)
      simpa using h0
    have hts' : ∀ j (hj : j < ts.length), ((ts[j] : Fin q) : ℕ) = c + 1 + j := by
      intro j hj
      have h0 := hts (j + 1) (by rw [List.length_cons]; omega)
      simp only [List.getElem_cons_succ] at h0
      omega
    rw [List.flatMap_cons, Machine.run_append, replay_append]
    obtain ⟨h1, h2, h3⟩ := run_round_rel A w i xaux ξ hfix t hT
      (fun a ha => hag a (by rw [← ht]; exact ha)) hrel
    exact ih (c + 1) hts' _ _ h3 (fun a ha => h1 a (Fin.le_def.2 (by omega))) h2

/-- **The run and the replay agree.** -/
theorem run_core (ξ : Coef n) (x₀ : X) :
    Rel ((fieldMachine A w i xaux).run ξ (allSteps i q)
        ((0, 0, x₀), 0, ContinuousLinearMap.id ℝ (Coef n)))
      (replay A w i (A.replies (field ξ i) w) (allSteps i q) (core0 n q)) := by
  have hT : Machine.Tinv ξ (((0, 0, x₀), 0, ContinuousLinearMap.id ℝ (Coef n)) :
      (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n)) :=
    ⟨IsOProj.id, by simp⟩
  exact run_rounds_rel A w i xaux ξ (replies_fixed A w i ξ) (List.finRange q) 0
    (fun j hj => by simp) _ _ hT (fun a ha => absurd ha (Nat.not_lt_zero _)) ⟨rfl, rfl, rfl⟩

end Rel

end SampQueryLB.Dev.Energy

end

-- ==================== P2M.SampQueryLB.Params ====================

section

/-!
# Asymptotics of the parameters

Zhou, Suzuki, arXiv:2611.05813, §4.1 and (61): `h = ⌊(log n)^{1/3}/32⌋`, `Q = 2^{h+1}`,
`P = Q^64`, `K = Q^74`. Everything is expressed through `t_n = (log n)^{1/3}`, which tends to
infinity: `exp(t/64) ≤ Q ≤ exp(t/32 + 1)` and `n^ε = exp(ε t³)`. Hence `h → ∞`, every fixed power
of `Q` is `n^{o(1)}`, so is `Q^{a(h+1)}`, and `Q` dominates every multiple of `log n`.
-/

open Filter
open scoped Topology

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

noncomputable section

/-- `t_n = (log n)^{1/3}`. -/
def tt (n : ℕ) : ℝ := Real.log n ^ ((1 : ℝ) / 3)

lemma tt_nonneg (n : ℕ) : 0 ≤ tt n := Real.rpow_nonneg (Real.log_natCast_nonneg n) _

lemma tt_pow_three (n : ℕ) : tt n ^ 3 = Real.log n := by
  unfold tt
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.log_natCast_nonneg n)]
  norm_num

lemma tendsto_tt : Tendsto tt atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma hh_eq (n : ℕ) : hh n = ⌊tt n / 32⌋₊ := rfl

lemma hh_le (n : ℕ) : (hh n : ℝ) ≤ tt n / 32 := by
  rw [hh_eq]
  exact Nat.floor_le (div_nonneg (tt_nonneg n) (by norm_num))

lemma lt_hh_add_one (n : ℕ) : tt n / 32 < (hh n : ℝ) + 1 := by
  rw [hh_eq]
  exact Nat.lt_floor_add_one _

lemma QQ_cast (n : ℕ) : (QQ n : ℝ) = 2 ^ (hh n + 1) := by simp [QQ]

lemma two_le_QQ (n : ℕ) : 2 ≤ QQ n := by
  unfold QQ
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (hh n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma QQ_pos (n : ℕ) : 0 < QQ n := lt_of_lt_of_le (by norm_num) (two_le_QQ n)

lemma hh_succ_le_QQ (n : ℕ) : hh n + 1 ≤ QQ n := by
  unfold QQ
  exact Nat.lt_two_pow_self.le

lemma two_pow_le_QQ {N n : ℕ} (h : N ≤ hh n) : 2 ^ (N + 1) ≤ QQ n := by
  unfold QQ
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

/-- `Q ≤ exp(t/32 + 1)`. -/
lemma QQ_le_exp (n : ℕ) : (QQ n : ℝ) ≤ Real.exp (tt n / 32 + 1) := by
  rw [QQ_cast]
  calc (2 : ℝ) ^ (hh n + 1) ≤ Real.exp 1 ^ (hh n + 1) :=
        pow_le_pow_left₀ (by norm_num) two_le_exp_one _
    _ = Real.exp (((hh n + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
    _ ≤ Real.exp (tt n / 32 + 1) := by
        apply Real.exp_le_exp.2
        push_cast
        linarith [hh_le n]

/-- `exp(t/64) ≤ Q`. -/
lemma exp_le_QQ (n : ℕ) : Real.exp (tt n / 64) ≤ QQ n := by
  rw [QQ_cast]
  calc Real.exp (tt n / 64) ≤ Real.exp (((hh n + 1 : ℕ) : ℝ) * (1 / 2)) := by
        apply Real.exp_le_exp.2
        push_cast
        linarith [lt_hh_add_one n]
    _ = Real.exp (1 / 2) ^ (hh n + 1) := Real.exp_nat_mul _ _
    _ ≤ 2 ^ (hh n + 1) := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two _

/-- `n^ε = exp(ε t³)`. -/
lemma rpow_natCast_eq_exp {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    (n : ℝ) ^ ε = Real.exp (ε * tt n ^ 3) := by
  rw [tt_pow_three, Real.rpow_def_of_pos (by exact_mod_cast hn), mul_comm]

/-- `h → ∞`. -/
lemma eventually_le_hh (N : ℕ) : ∀ᶠ n in atTop, N ≤ hh n := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (32 * (N : ℝ))] with n hn
  rw [hh_eq]
  apply Nat.le_floor
  linarith

/-- Every fixed power of `Q` is `n^{o(1)}`. -/
lemma eventually_QQ_pow_le (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (QQ n : ℝ) ^ a ≤ (n : ℝ) ^ ε := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 1 (2 * a / ε)),
    eventually_ge_atTop 1] with n ht hn
  have ht1 : 1 ≤ tt n := le_trans (le_max_left _ _) ht
  have ht2 : 2 * (a : ℝ) / ε ≤ tt n := le_trans (le_max_right _ _) ht
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rw [rpow_natCast_eq_exp hn]
  calc (QQ n : ℝ) ^ a ≤ Real.exp (tt n / 32 + 1) ^ a :=
        pow_le_pow_left₀ (by positivity) (QQ_le_exp n) _
    _ = Real.exp ((a : ℝ) * (tt n / 32 + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (ε * tt n ^ 3) := by
        apply Real.exp_le_exp.2
        have h1 : (a : ℝ) * (tt n / 32 + 1) ≤ 2 * a * tt n := by nlinarith
        have h2 : 2 * (a : ℝ) ≤ ε * tt n := by
          rw [div_le_iff₀ hε] at ht2; linarith
        have h3 : 2 * (a : ℝ) * tt n ≤ ε * tt n * tt n :=
          mul_le_mul_of_nonneg_right h2 (tt_nonneg n)
        have h4 : 0 ≤ ε * tt n ^ 2 * (tt n - 1) :=
          mul_nonneg (mul_nonneg hε.le (sq_nonneg _)) (sub_nonneg.2 ht1)
        nlinarith

/-- `Q^{a(h+1)}` is `n^{o(1)}`. -/
lemma eventually_QQ_pow_hh_le (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (QQ n : ℝ) ^ (a * (hh n + 1)) ≤ (n : ℝ) ^ ε := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 1 (4 * a / ε)),
    eventually_ge_atTop 1] with n ht hn
  have ht1 : 1 ≤ tt n := le_trans (le_max_left _ _) ht
  have ht2 : 4 * (a : ℝ) / ε ≤ tt n := le_trans (le_max_right _ _) ht
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hh1 : (hh n : ℝ) + 1 ≤ 2 * tt n := by linarith [hh_le n]
  have hh0 : (0 : ℝ) ≤ (hh n : ℝ) + 1 := by positivity
  rw [rpow_natCast_eq_exp hn]
  calc (QQ n : ℝ) ^ (a * (hh n + 1)) ≤ Real.exp (tt n / 32 + 1) ^ (a * (hh n + 1)) :=
        pow_le_pow_left₀ (by positivity) (QQ_le_exp n) _
    _ = Real.exp (((a * (hh n + 1) : ℕ) : ℝ) * (tt n / 32 + 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (ε * tt n ^ 3) := by
        apply Real.exp_le_exp.2
        push_cast
        have h0 : tt n / 32 + 1 ≤ 2 * tt n := by linarith
        have h1 : (a : ℝ) * ((hh n : ℝ) + 1) * (tt n / 32 + 1) ≤ a * (2 * tt n) * (2 * tt n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hh1 ha) h0 (by linarith)
            (by positivity)
        have h2 : 4 * (a : ℝ) ≤ ε * tt n := by
          rw [div_le_iff₀ hε] at ht2; linarith
        have h3 : 4 * (a : ℝ) * tt n ^ 2 ≤ ε * tt n * tt n ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        nlinarith

/-- `Q` dominates every multiple of `log n`. -/
lemma eventually_mul_log_le_QQ (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) ≤ (QQ n : ℝ) := by
  filter_upwards [tendsto_tt.eventually_ge_atTop (max 0 (256 ^ 4 * C))] with n ht
  have ht0 : 0 ≤ tt n := tt_nonneg n
  have ht2 : 256 ^ 4 * C ≤ tt n := le_trans (le_max_right _ _) ht
  have h1 : tt n / 256 + 1 ≤ Real.exp (tt n / 256) := Real.add_one_le_exp _
  have h2 : (tt n / 256) ^ 4 ≤ Real.exp (tt n / 256) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h3 : Real.exp (tt n / 256) ^ 4 = Real.exp (tt n / 64) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : C * tt n ^ 3 ≤ (tt n / 256) ^ 4 := by
    have h5 : C * tt n ^ 3 ≤ tt n / 256 ^ 4 * tt n ^ 3 :=
      mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (by positivity)]; linarith)
        (by positivity)
    calc C * tt n ^ 3 ≤ tt n / 256 ^ 4 * tt n ^ 3 := h5
      _ = (tt n / 256) ^ 4 := by ring
  rw [← tt_pow_three]
  calc C * tt n ^ 3 ≤ (tt n / 256) ^ 4 := h4
    _ ≤ Real.exp (tt n / 64) := by rw [← h3]; exact h2
    _ ≤ QQ n := exp_le_QQ n

end

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Beta ====================

section

/-!
# A lower bound for the amplitudes `β_i`

Zhou, Suzuki, arXiv:2611.05813, (18) and Proposition 4.2 (3) (pp. 26–28): with
`β_0 = η_* λ` and `β_i = η_* λ (Σ_{j<i} D_j/β_j)^{-1}`, every `β_i`, `i ≤ h`, is at least `n^{-1/16}`
for all large `n`.

The recursion gives `s_{i+1} = s_i (1 + D_i/θ)` for `i ≥ 1`, where `s_i = Σ_{j<i} D_j/β_j` and
`θ = η_* λ`. Each `D_j` is at most `C_g Q^{458 + 296(h+1)}` (`DD_le`), so `β_i ≥ θ ρ^{-i}` with
`ρ = 2 C_g Q^{458 + 296(h+1)}/θ` (`beta_ge`), and `ρ^h/θ ≤ Q^{462(h+1)} Q^{296(h+1)²}`, where the
second factor is at most `n^{1/20}` because `Q^{(h+1)²} = 2^{(h+1)³}` and `(h+1)³ ≤ log n / 13824`
for large `n`.
-/

open Filter

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

/-- `Q^{296(h+1)²} ≤ n^{1/20}` for large `n`. -/
lemma eventually_QQ_pow_hh_sq_le :
    ∀ᶠ n : ℕ in atTop, (QQ n : ℝ) ^ (296 * (hh n + 1) ^ 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
  filter_upwards [tendsto_tt.eventually_ge_atTop 96, eventually_ge_atTop 1] with n ht hn
  have ht0 := tt_nonneg n
  have hh1 : (hh n : ℝ) + 1 ≤ tt n / 24 := by linarith [hh_le n]
  have hq : tt n / 32 + 1 ≤ tt n / 24 := by linarith
  rw [rpow_natCast_eq_exp hn]
  calc (QQ n : ℝ) ^ (296 * (hh n + 1) ^ 2)
      ≤ Real.exp (tt n / 32 + 1) ^ (296 * (hh n + 1) ^ 2) :=
        pow_le_pow_left₀ (by positivity) (QQ_le_exp n) _
    _ = Real.exp (((296 * (hh n + 1) ^ 2 : ℕ) : ℝ) * (tt n / 32 + 1)) :=
        (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (1 / 20 * tt n ^ 3) := by
        apply Real.exp_le_exp.2
        push_cast
        have h1 : ((hh n : ℝ) + 1) ^ 2 ≤ (tt n / 24) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hh1 2
        have h2 : 296 * ((hh n : ℝ) + 1) ^ 2 * (tt n / 32 + 1) ≤
            296 * (tt n / 24) ^ 2 * (tt n / 24) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hq (by positivity)
            (by positivity)
        have h3 : 296 * (tt n / 24) ^ 2 * (tt n / 24) = 296 / 13824 * tt n ^ 3 := by ring
        have h4 : (0 : ℝ) ≤ tt n ^ 3 := by positivity
        nlinarith

/-- Every constant is eventually below `Q`. -/
lemma eventually_const_le_QQ (A : ℝ) : ∀ᶠ n : ℕ in atTop, A ≤ (QQ n : ℝ) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt A (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_le_hh N] with n hn
  have h1 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
  have h2 : ((2 ^ (N + 1) : ℕ) : ℝ) ≤ (QQ n : ℝ) := by exact_mod_cast two_pow_le_QQ hn
  push_cast at h2
  linarith

lemma sum_pow_le {K : ℝ} (hK : 2 ≤ K) (m : ℕ) : ∑ k ∈ Finset.range m, K ^ k ≤ K ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h0 : 0 ≤ K ^ m := by positivity
    nlinarith

lemma one_le_sum_pow {K : ℝ} (hK : 0 ≤ K) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ ∑ k ∈ Finset.range m, K ^ k := by
  have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.2 (by omega)
  have h1 := Finset.single_le_sum (f := fun k => K ^ k) (fun k _ => pow_nonneg hK k) h0
  simpa using h1

section Bounds

variable (n : ℕ)

lemma QQ_two_le : (2 : ℝ) ≤ (QQ n : ℝ) := by exact_mod_cast two_le_QQ n

lemma PP_cast : (PP n : ℝ) = (QQ n : ℝ) ^ 64 := by simp [PP]

lemma KK_cast : (KK n : ℝ) = (QQ n : ℝ) ^ 74 := by simp [KK]

lemma hh_succ_le_QQ_real : (hh n : ℝ) + 1 ≤ (QQ n : ℝ) := by
  exact_mod_cast hh_succ_le_QQ n

/-- The partial sums `Σ_{k<m} K^k`, `1 ≤ m ≤ h + 1`, lie between `1` and `Q^{74(h+1)}`. -/
lemma sumK_bounds {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ hh n + 1) :
    1 ≤ ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k ∧
      ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k ≤ (QQ n : ℝ) ^ (74 * (hh n + 1)) := by
  have hQ := QQ_two_le n
  have hK : (2 : ℝ) ≤ (KK n : ℝ) := by
    rw [KK_cast]
    calc (2 : ℝ) ≤ (QQ n : ℝ) ^ 1 := by rw [pow_one]; exact hQ
      _ ≤ (QQ n : ℝ) ^ 74 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨one_le_sum_pow (by linarith) hm1, (sum_pow_le hK m).trans ?_⟩
  rw [KK_cast, ← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left 74 hm)

/-- `0 < log(2 P S) ≤ Q^{65 + 74(h+1)}` and `0 < log(2P) ≤ Q^65`. -/
lemma log_bounds {Sr : ℝ} (hS1 : 1 ≤ Sr) (hS : Sr ≤ (QQ n : ℝ) ^ (74 * (hh n + 1))) :
    0 < Real.log (2 * PP n * Sr) ∧
      Real.log (2 * PP n * Sr) ≤ (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) := by
  have hQ := QQ_two_le n
  have hP1 : (1 : ℝ) ≤ (PP n : ℝ) := by
    rw [PP_cast]
    exact one_le_pow₀ (by linarith)
  have h1 : (2 : ℝ) ≤ 2 * PP n * Sr := by nlinarith
  refine ⟨Real.log_pos (by linarith), ?_⟩
  calc Real.log (2 * PP n * Sr) ≤ 2 * PP n * Sr := Real.log_le_self (by linarith)
    _ ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 64 * (QQ n : ℝ) ^ (74 * (hh n + 1)) := by
        rw [PP_cast]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hQ (by positivity)) hS (by linarith)
          (by positivity)
    _ = (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) := by ring

end Bounds

/-- `0 < D_j ≤ C_g Q^{458 + 296(h+1)}`. -/
lemma DD_le (c : Consts) (hCg : 1 ≤ c.Cg) (n j : ℕ) :
    0 < DD c n j ∧ DD c n j ≤ c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) := by
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = hh n - j + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmh : m ≤ hh n + 1 := by omega
  obtain ⟨Sr, hSr⟩ : ∃ Sr : ℝ, Sr = ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k := ⟨_, rfl⟩
  obtain ⟨hS1, hS⟩ := sumK_bounds n hm1 hmh
  rw [← hSr] at hS1 hS
  obtain ⟨hL0, hL⟩ := log_bounds n hS1 hS
  have hP : (PP n : ℝ) ^ 5 = (QQ n : ℝ) ^ 320 := by rw [PP_cast, ← pow_mul]
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmQ : (m : ℝ) ≤ (QQ n : ℝ) := by
    have h1 : (m : ℝ) ≤ (hh n : ℝ) + 1 := by exact_mod_cast hmh
    linarith [hh_succ_le_QQ_real n]
  -- `√log(2P)`
  have hlogP := log_bounds n (le_refl (1 : ℝ)) (one_le_pow₀ hQ1)
  rw [mul_one] at hlogP
  have hsq0 : 0 < Real.sqrt (Real.log (2 * PP n)) := Real.sqrt_pos.2 hlogP.1
  have hsq : Real.sqrt (Real.log (2 * PP n)) ≤ (QQ n : ℝ) ^ 65 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : Real.log (2 * PP n) ≤ (QQ n : ℝ) ^ 65 := by
      have h2 := Real.log_le_self (by positivity : (0 : ℝ) ≤ 2 * PP n)
      have h3 : 2 * (PP n : ℝ) ≤ (QQ n : ℝ) ^ 65 := by
        rw [PP_cast]
        calc 2 * (QQ n : ℝ) ^ 64 ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 64 :=
              mul_le_mul_of_nonneg_right hQ (by positivity)
          _ = (QQ n : ℝ) ^ 65 := by ring
      linarith
    have h4 : (1 : ℝ) ≤ (QQ n : ℝ) ^ 65 := one_le_pow₀ hQ1
    nlinarith
  have h100 : (100 : ℝ) ≤ (QQ n : ℝ) ^ 7 := by
    calc (100 : ℝ) ≤ 2 ^ 7 := by norm_num
      _ ≤ (QQ n : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hQ 7
  have hS3 : Sr ^ 3 ≤ ((QQ n : ℝ) ^ (74 * (hh n + 1))) ^ 3 :=
    pow_le_pow_left₀ (by linarith) hS 3
  have hDD : DD c n j = c.Cg * (PP n : ℝ) ^ 5 * (m : ℝ) * Real.sqrt (Real.log (2 * PP n)) * 100 *
      Sr ^ 3 * Real.log (2 * PP n * Sr) := by
    unfold DD epsG
    rw [hSr, hm]
    ring
  have hCg0 : 0 < c.Cg := by linarith
  rw [hDD, hP]
  constructor
  · have hS0 : 0 < Sr := by linarith
    positivity
  · calc c.Cg * (QQ n : ℝ) ^ 320 * (m : ℝ) * Real.sqrt (Real.log (2 * PP n)) * 100 * Sr ^ 3 *
          Real.log (2 * PP n * Sr)
        ≤ c.Cg * (QQ n : ℝ) ^ 320 * (QQ n : ℝ) * (QQ n : ℝ) ^ 65 * (QQ n : ℝ) ^ 7 *
          ((QQ n : ℝ) ^ (74 * (hh n + 1))) ^ 3 * (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) := by
          have hS0 : 0 ≤ Sr := by linarith
          gcongr
      _ = c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) := by ring

/-- The recursion for `β`: `β_i ≥ θ ρ^{-i}` when `1 + D_j/θ ≤ ρ` for every `j`. -/
lemma beta_ge (c : Consts) (n : ℕ) {θ ρ : ℝ} (hθ : θ = c.eta * lamN c n) (hθ0 : 0 < θ)
    (hD : ∀ j, 0 < DD c n j) (hρ : ∀ j, 1 + DD c n j / θ ≤ ρ) (i : ℕ) :
    θ / ρ ^ i ≤ beta c n i := by
  have hρ1 : 1 ≤ ρ := by
    have h1 := hρ 0
    have h2 : 0 ≤ DD c n 0 / θ := div_nonneg (hD 0).le hθ0.le
    linarith
  have hρ0 : 0 < ρ := by linarith
  have key : ∀ i : ℕ, 0 < (betaAux c n (i + 1)).2 ∧ (betaAux c n (i + 1)).2 ≤ ρ ^ (i + 1) ∧
      (betaAux c n (i + 1)).1 = θ / (betaAux c n (i + 1)).2 := by
    intro i
    induction i with
    | zero =>
      have e : betaAux c n 1 = (θ * (0 + DD c n 0 / θ)⁻¹, 0 + DD c n 0 / θ) := by
        rw [hθ]
        rfl
      rw [e]
      have h2 : 0 < DD c n 0 / θ := div_pos (hD 0) hθ0
      refine ⟨by simpa using h2, ?_, ?_⟩
      · rw [zero_add, pow_one]
        linarith [hρ 0]
      · exact (div_eq_mul_inv _ _).symm
    | succ i ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (betaAux c n (i + 1)).2 := ⟨_, rfl⟩
      rw [← hs] at ih1 ih2 ih3
      have e : betaAux c n (i + 1 + 1) =
          (θ * (s + DD c n (i + 1) / (betaAux c n (i + 1)).1)⁻¹,
            s + DD c n (i + 1) / (betaAux c n (i + 1)).1) := by
        rw [hθ, hs]
        rfl
      rw [e, ih3]
      have e2 : s + DD c n (i + 1) / (θ / s) = s * (1 + DD c n (i + 1) / θ) := by
        field_simp
      rw [e2]
      have h3 : 0 < 1 + DD c n (i + 1) / θ := by
        have := div_pos (hD (i + 1)) hθ0
        linarith
      refine ⟨mul_pos ih1 h3, ?_, ?_⟩
      · rw [pow_succ]
        exact mul_le_mul ih2 (hρ (i + 1)) h3.le (by positivity)
      · exact (div_eq_mul_inv _ _).symm
  cases i with
  | zero =>
    have e : beta c n 0 = θ := by
      rw [hθ]
      rfl
    rw [e, pow_zero, div_one]
  | succ i =>
    obtain ⟨h1, h2, h3⟩ := key i
    have e : beta c n (i + 1) = (betaAux c n (i + 1)).1 := rfl
    rw [e, h3]
    exact div_le_div_of_nonneg_left hθ0.le h1 h2

/-- **The amplitudes are at least `n^{-1/16}`** (Proposition 4.2 (3) of the source, for every
level). -/
theorem eventually_beta_ge (c : Consts) (hCg : 1 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hlam : 0 < c.lam) (hlam1 : c.lam ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, i ≤ hh n → (n : ℝ) ^ (-((1 : ℝ) / 16)) ≤ beta c n i := by
  filter_upwards [eventually_QQ_pow_hh_sq_le,
    eventually_QQ_pow_hh_le 462 (by norm_num : (0 : ℝ) < 1 / 100),
    eventually_const_le_QQ (2 * c.Cg), eventually_const_le_QQ (1 / (c.eta * c.lam)),
    eventually_ge_atTop 1] with n hsq hlin hA1 hA2 hn i hi
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = hh n + 1 := ⟨_, rfl⟩
  rw [← hH] at hsq hlin
  have hHQ : (H : ℝ) ≤ (QQ n : ℝ) := by
    rw [hH]
    push_cast
    exact hh_succ_le_QQ_real n
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
    rw [hH]
    push_cast
    have : (0 : ℝ) ≤ (hh n : ℝ) := Nat.cast_nonneg _
    linarith
  -- `θ` and `1/θ ≤ Q³`
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = c.eta * lamN c n := ⟨_, rfl⟩
  have hθe : θ = c.eta * c.lam / (H : ℝ) ^ 2 := by
    rw [hθ, hH]
    unfold lamN
    push_cast
    ring
  have hel : 0 < c.eta * c.lam := mul_pos hη hlam
  have hθ0 : 0 < θ := by
    rw [hθe]
    positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθe, div_le_one (by positivity)]
    have h1 : c.eta * c.lam ≤ 1 := by nlinarith
    have h2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := one_le_pow₀ hH1
    linarith
  have hθinv : 1 / θ ≤ (QQ n : ℝ) ^ 3 := by
    have e : 1 / θ = 1 / (c.eta * c.lam) * (H : ℝ) ^ 2 := by
      rw [hθe]
      field_simp
    rw [e]
    calc 1 / (c.eta * c.lam) * (H : ℝ) ^ 2 ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 2 :=
          mul_le_mul hA2 (pow_le_pow_left₀ (by linarith) hHQ 2) (by positivity) (by linarith)
      _ = (QQ n : ℝ) ^ 3 := by ring
  -- `ρ`
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 458 + 296 * H := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = 2 * c.Cg * (QQ n : ℝ) ^ E / θ := ⟨_, rfl⟩
  have hD := fun j => DD_le c hCg n j
  rw [← hH, ← hE] at hD
  have hQE : (1 : ℝ) ≤ (QQ n : ℝ) ^ E := one_le_pow₀ hQ1
  have hρ : ∀ j, 1 + DD c n j / θ ≤ ρ := by
    intro j
    have h1 : DD c n j / θ ≤ c.Cg * (QQ n : ℝ) ^ E / θ :=
      div_le_div_of_nonneg_right (hD j).2 hθ0.le
    have h2 : 1 ≤ c.Cg * (QQ n : ℝ) ^ E / θ := by
      rw [le_div_iff₀ hθ0]
      nlinarith
    rw [hρd]
    have e : 2 * c.Cg * (QQ n : ℝ) ^ E / θ =
        c.Cg * (QQ n : ℝ) ^ E / θ + c.Cg * (QQ n : ℝ) ^ E / θ := by ring
    rw [e]
    linarith
  have hρ1 : 1 ≤ ρ := by
    have h1 := hρ 0
    have h2 : 0 ≤ DD c n 0 / θ := div_nonneg (hD 0).1.le hθ0.le
    linarith
  have hρle : ρ ≤ (QQ n : ℝ) ^ (E + 4) := by
    rw [hρd, div_eq_mul_one_div]
    calc 2 * c.Cg * (QQ n : ℝ) ^ E * (1 / θ) ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ E * (QQ n : ℝ) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA1 (by positivity)) hθinv
            (by positivity) (by positivity)
      _ = (QQ n : ℝ) ^ (E + 4) := by ring
  -- `ρ^i / θ ≤ n^{1/16}`
  have hiH : i + 1 ≤ H := by omega
  have hbig : ρ ^ i * (1 / θ) ≤ (n : ℝ) ^ ((1 : ℝ) / 16) := by
    calc ρ ^ i * (1 / θ) ≤ ((QQ n : ℝ) ^ (E + 4)) ^ i * (QQ n : ℝ) ^ (E + 4) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hρle i)
            (hθinv.trans (pow_le_pow_right₀ hQ1 (by omega))) (by positivity) (by positivity)
      _ = (QQ n : ℝ) ^ ((E + 4) * (i + 1)) := by ring
      _ ≤ (QQ n : ℝ) ^ ((E + 4) * H) := pow_le_pow_right₀ hQ1 (Nat.mul_le_mul_left _ hiH)
      _ = (QQ n : ℝ) ^ (462 * H) * (QQ n : ℝ) ^ (296 * H ^ 2) := by
          rw [hE, ← pow_add]
          congr 1
          ring
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 20) :=
          mul_le_mul hlin hsq (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 100 + 1 / 20) := (Real.rpow_add hn0 _ _).symm
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 16) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hb := beta_ge c n hθ hθ0 (fun j => (hD j).1) hρ i
  refine le_trans ?_ hb
  rw [Real.rpow_neg hn0.le, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : ρ ^ i * (1 / θ) * θ = ρ ^ i := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hbig hθ0.le]

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Thm6b ====================

section

/-!
# Theorem 6: the error is `o(β_i)`

Zhou, Suzuki, arXiv:2611.05813, Theorem 6 (p. 34), last assertion: for `q < Q` and
`log(1/ζ) = n^{o(1)}`,

`C (√(h−i+1) q + √log(2P/ζ)) / (√n min_p a_{i,p}) = o(β_i)`.

The numerator is at most `3 C n^{1/100}`, `min_p a_{i,p} ≥ Q^{-(322 + 222(h+1))} ≥ n^{-1/50}`
(`aMin_ge`), and `β_i ≥ n^{-1/16}` (`eventually_beta_ge`). The assertion holds for all constants
with `C_g ≥ 1`, `0 < η_* ≤ 1`, `0 < λ_* ≤ 1/2`.
-/

open Filter

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

lemma four_mem_degs (n : ℕ) : 4 ∈ degs n := by
  unfold degs
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, le_refl 4, ⟨2, rfl⟩⟩
  have h : 2 ^ 64 ≤ PP n := by
    unfold PP
    exact Nat.pow_le_pow_left (two_le_QQ n) 64
  have h4 : (4 : ℕ) ≤ 2 ^ 64 := by norm_num
  omega

instance degNonempty (n : ℕ) : Nonempty (Deg n) := ⟨⟨4, four_mem_degs n⟩⟩

lemma deg_bounds {n : ℕ} (p : Deg n) : 4 ≤ p.1 ∧ p.1 ≤ PP n := by
  have h := p.2
  unfold degs at h
  rw [Finset.mem_filter, Finset.mem_range] at h
  exact ⟨h.2.1, by omega⟩

/-- `a_{i,p} ≥ Q^{-(322 + 222(h+1))}`. -/
lemma aa_ge (n : ℕ) (i : Lvl n) (p : Deg n) :
    1 / (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) ≤ aa n i p := by
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = hh n - i + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmh : m ≤ hh n + 1 := by omega
  have hScast : (S n i : ℝ) = ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k := by
    unfold S
    rw [hm]
    push_cast
    rfl
  obtain ⟨hS1, hS⟩ := sumK_bounds n hm1 hmh
  rw [← hScast] at hS1 hS
  obtain ⟨hL0, hL⟩ := log_bounds n hS1 hS
  obtain ⟨hp4, hpP⟩ := deg_bounds p
  have hp0 : (0 : ℝ) < (p.1 : ℝ) := by
    have : (4 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp4
    linarith
  have hpQ : (p.1 : ℝ) ≤ (QQ n : ℝ) ^ 64 := by
    rw [← PP_cast]
    exact_mod_cast hpP
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmQ : (m : ℝ) ≤ (QQ n : ℝ) := by
    have h1 : (m : ℝ) ≤ (hh n : ℝ) + 1 := by exact_mod_cast hmh
    linarith [hh_succ_le_QQ_real n]
  have hY1 : (1 : ℝ) ≤ (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := one_le_pow₀ hQ1
  have hprod : (m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i) ≤
      (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by
    calc (m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i)
        ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ (65 + 74 * (hh n + 1)) :=
          mul_le_mul hmQ hL hL0.le (by linarith)
      _ = (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by ring
  have hsq0 : 0 < Real.sqrt ((m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i)) :=
    Real.sqrt_pos.2 (mul_pos (by linarith) hL0)
  have hsq : Real.sqrt ((m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i)) ≤
      (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hS0 : (0 : ℝ) < (S n i : ℝ) := by linarith
  unfold aa
  rw [← hm]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (p.1 : ℝ) ^ 4 * (S n i : ℝ) ^ 2 *
        Real.sqrt ((m : ℝ) * Real.log (2 * (PP n : ℝ) * S n i))
      ≤ ((QQ n : ℝ) ^ 64) ^ 4 * ((QQ n : ℝ) ^ (74 * (hh n + 1))) ^ 2 *
          (QQ n : ℝ) ^ (66 + 74 * (hh n + 1)) := by
        gcongr
    _ = (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) := by ring

/-- `min_p a_{i,p} ≥ Q^{-(322 + 222(h+1))}`. -/
lemma aMin_ge (n : ℕ) (i : Lvl n) :
    1 / (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) ≤ aMin n i :=
  le_ciInf fun p => aa_ge n i p

/-- **Theorem 6, last assertion.** -/
theorem theorem_6_b (C : ℝ) (hC : 0 ≤ C) :
    ForChosenConstants fun c =>
      ∀ ζ : ℕ → ℝ, (∀ n, 0 < ζ n ∧ ζ n < 1 / 2) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Real.log (1 / ζ n) ≤ (n : ℝ) ^ ε) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (i : Lvl n) (q : ℕ), 1 ≤ q → q < QQ n →
          C * (Real.sqrt ((hh n - i + 1 : ℕ) : ℝ) * q +
              Real.sqrt (Real.log (2 * PP n / ζ n))) / (Real.sqrt n * aMin n i) ≤
            ε * beta c n i := by
  refine ⟨0, fun Cf _ _ => ⟨1, fun Cg hCg _ => ⟨1, one_pos, 1, one_pos,
    fun eta lam heta heta1 _ hlam hlam1 _ _ => ?_⟩⟩⟩
  intro ζ hζ hζlog ε hε
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_beta_ge ⟨Cf, Cg, eta, lam⟩ hCg heta heta1 hlam hlam1,
    eventually_QQ_pow_le 65 (by norm_num : (0 : ℝ) < 1 / 100),
    eventually_QQ_pow_le 322 (by norm_num : (0 : ℝ) < 1 / 100),
    eventually_QQ_pow_hh_le 222 (by norm_num : (0 : ℝ) < 1 / 100),
    hζlog (1 / 100) (by norm_num), eventually_ge_atTop 1,
    htend.eventually_ge_atTop (4 * C / ε)] with n hβ hQ65 hQ322 hQ222 hlogζ hn hbig i q hq1 hqQ
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (n : ℝ) ^ ((1 : ℝ) / 100) := ⟨_, rfl⟩
  rw [← hr] at hQ65 hQ322 hQ222 hlogζ
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact Real.one_le_rpow hn1 (by norm_num)
  -- the numerator
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = hh n - i + 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hmQ : (m : ℝ) ≤ (QQ n : ℝ) := by
    have h1 : m ≤ hh n + 1 := by omega
    have h2 : (m : ℝ) ≤ (hh n : ℝ) + 1 := by exact_mod_cast h1
    linarith [hh_succ_le_QQ_real n]
  have hsm : Real.sqrt (m : ℝ) ≤ (QQ n : ℝ) := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hqQ' : (q : ℝ) ≤ (QQ n : ℝ) := by exact_mod_cast hqQ.le
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hQ2 : (QQ n : ℝ) * (QQ n : ℝ) ≤ r := by
    have h1 : (QQ n : ℝ) * (QQ n : ℝ) = (QQ n : ℝ) ^ 2 := by ring
    rw [h1]
    exact (pow_le_pow_right₀ hQ1 (by norm_num)).trans hQ65
  have hfirst : Real.sqrt (m : ℝ) * q ≤ r :=
    (mul_le_mul hsm hqQ' hq0 (by linarith)).trans hQ2
  have hζ0 := (hζ n).1
  have hlogP := log_bounds n (le_refl (1 : ℝ)) (one_le_pow₀ hQ1)
  rw [mul_one] at hlogP
  have hlog2P : Real.log (2 * (PP n : ℝ)) ≤ r := by
    have h2 := Real.log_le_self (by positivity : (0 : ℝ) ≤ 2 * PP n)
    have h3 : 2 * (PP n : ℝ) ≤ (QQ n : ℝ) ^ 65 := by
      rw [PP_cast]
      calc 2 * (QQ n : ℝ) ^ 64 ≤ (QQ n : ℝ) * (QQ n : ℝ) ^ 64 :=
            mul_le_mul_of_nonneg_right hQ (by positivity)
        _ = (QQ n : ℝ) ^ 65 := by ring
    linarith
  have hlogsum : Real.log (2 * PP n / ζ n) ≤ 2 * r := by
    have hP0 : (0 : ℝ) < 2 * PP n := by
      have : (0 : ℝ) < (PP n : ℝ) := by rw [PP_cast]; positivity
      linarith
    have e : 2 * (PP n : ℝ) / ζ n = 2 * PP n * (1 / ζ n) := by ring
    rw [e, Real.log_mul hP0.ne' (by positivity)]
    linarith
  have hsecond : Real.sqrt (Real.log (2 * PP n / ζ n)) ≤ 2 * r := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hnum : Real.sqrt (m : ℝ) * q + Real.sqrt (Real.log (2 * PP n / ζ n)) ≤ 3 * r := by
    linarith
  have hnum0 : 0 ≤ Real.sqrt (m : ℝ) * q + Real.sqrt (Real.log (2 * PP n / ζ n)) :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hq0) (Real.sqrt_nonneg _)
  -- the denominator
  have hQa : (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) ≤ r * r := by
    rw [pow_add]
    exact mul_le_mul hQ322 hQ222 (by positivity) (by linarith)
  have hQa0 : (0 : ℝ) < (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) := by positivity
  have hamin : 1 / (r * r) ≤ aMin n i :=
    (one_div_le_one_div_of_le hQa0 hQa).trans (aMin_ge n i)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hr0 : 0 < r := by linarith
  have hden : Real.sqrt n / (r * r) ≤ Real.sqrt n * aMin n i := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hamin hsn.le
  have hden0 : 0 < Real.sqrt n / (r * r) := by positivity
  -- combine
  have hβi := hβ i (Nat.lt_succ_iff.1 i.2)
  have hlhs : C * (Real.sqrt (m : ℝ) * q + Real.sqrt (Real.log (2 * PP n / ζ n))) /
      (Real.sqrt n * aMin n i) ≤ C * (3 * r) / (Real.sqrt n / (r * r)) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum hC) hden0 hden
  refine hlhs.trans ?_
  -- `3 C r³ / √n ≤ ε n^{-1/16}`
  have e1 : C * (3 * r) / (Real.sqrt n / (r * r)) = 3 * C * (r ^ 3 / Real.sqrt n) := by
    field_simp
  have hr3 : r ^ 3 / Real.sqrt n = (n : ℝ) ^ (-((47 : ℝ) / 100)) := by
    rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
      ← Real.rpow_sub hn0]
    congr 1
    norm_num
  have h4C : 4 * C ≤ ε * (n : ℝ) ^ ((2 : ℝ) / 5) := by
    have h := hbig
    rw [div_le_iff₀ hε] at h
    linarith
  have hx0 : (0 : ℝ) < (n : ℝ) ^ (-((47 : ℝ) / 100)) := Real.rpow_pos_of_pos hn0 _
  rw [e1, hr3]
  calc 3 * C * (n : ℝ) ^ (-((47 : ℝ) / 100))
      ≤ ε * (n : ℝ) ^ ((2 : ℝ) / 5) * (n : ℝ) ^ (-((47 : ℝ) / 100)) :=
        mul_le_mul_of_nonneg_right (by linarith) hx0.le
    _ = ε * (n : ℝ) ^ ((2 : ℝ) / 5 + -((47 : ℝ) / 100)) := by
        rw [mul_assoc, ← Real.rpow_add hn0]
    _ ≤ ε * (n : ℝ) ^ (-((1 : ℝ) / 16)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hε.le
    _ ≤ ε * beta ⟨Cf, Cg, eta, lam⟩ n i := mul_le_mul_of_nonneg_left hβi hε.le

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Energy.Terminal ====================

section

/-!
# The coefficients `B_t` and the error of the energy

Zhou, Suzuki, arXiv:2611.05813, Theorem 6 (p. 34), the deterministic part.

At the end of the run the hidden coefficients split as `Ξ = Λ(β) + σ + (Ξ − π)`: the fresh part,
a combination `Σ_a D Φ_i(y_a) β_a` of tangential derivative representers, the seen part with
`‖σ‖² ≤ s₂`, and the unobserved part. By (38) the fresh part contributes
`n a_p² · p Σ_a B_a T_a^{p−1}` to `⟨Ξ, Φ_{i,p}(X)⟩`, with coefficients `B_a` that do not depend on
the degree. Hence

`|energy_p − p Σ_a B_a T_a^{p−1}| ≤ (√s₂ ‖Φ_{i,p}(X)‖ + |⟨Ξ − π, Φ_{i,p}(X)⟩|) / (n a_p²)`

(`energy_error`). The coefficient `B_a` is written with the feature of degree `4`, as
`⟨Φ_{i,4}(X), D Φ_{i,4}(y_a) β_a⟩ / (4 n a_4² T_a³)`; it is a function of the seed and the replies.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal ContDiff

namespace SampQueryLB.Dev.Energy

open SampQueryLB.WarmSLC OAI.LogConcaveSampling SampQueryLB.Dev.Gauss SampQueryLB.Dev.Tensor
  SampQueryLB.Dev

variable {n : ℕ} {O : Type} [MeasurableSpace O] {q : ℕ}

/-! ## Features of different degrees -/

lemma inner_feat_fderiv_ne (i : Lvl n) {p p' : Deg n} (h : p' ≠ p) (X y v : Point (dn n)) :
    ⟪feat i p X, fderiv ℝ (feat i p') y v⟫ = 0 := by
  have hF : HasFDerivAt (fun y' : Point (dn n) => ⟪feat i p X, feat i p' y'⟫)
      ((innerSL ℝ (feat i p X)).comp (fderiv ℝ (feat i p') y)) y :=
    (innerSL ℝ (feat i p X)).hasFDerivAt.comp y (differentiable_feat i p' y).hasFDerivAt
  have hz : (fun y' : Point (dn n) => ⟪feat i p X, feat i p' y'⟫) = fun _ => (0 : ℝ) := by
    funext y'
    exact inner_feat_ne (fun e => h (Prod.ext_iff.1 e).2) X y'
  rw [hz] at hF
  have h2 := hF.unique (hasFDerivAt_const (0 : ℝ) y)
  exact congrArg (fun L : Point (dn n) →L[ℝ] ℝ => L v) h2

lemma inner_feat_fderiv_featLevel (i : Lvl n) (p : Deg n) (X y v : Point (dn n)) :
    ⟪feat i p X, fderiv ℝ (featLevel i) y v⟫ = ⟪feat i p X, fderiv ℝ (feat i p) y v⟫ := by
  rw [fderiv_featLevel, inner_sum]
  exact Finset.sum_eq_single p (fun p' _ hp' => inner_feat_fderiv_ne i hp' X y v)
    (fun h => absurd (Finset.mem_univ p) h)

lemma aa_pos (n : ℕ) (i : Lvl n) (p : Deg n) : 0 < aa n i p := by
  have hQ := QQ_two_le n
  exact lt_of_lt_of_le (one_div_pos.2 (pow_pos (by linarith) _)) (aa_ge n i p)

/-! ## The coefficients -/

/-- The degree `4`. -/
def p4 (n : ℕ) : Deg n := ⟨4, four_mem_degs n⟩

/-- The coefficient of a tangential direction, written with the feature of degree `4`, times a
power of the node, is the coefficient of (38) times the power of `T_i`. -/
lemma Bcoef_core (i : Lvl n) (hn : 0 < n) (X : Point (dn n)) {y v : Point (dn n)}
    (hv : ∀ l, ⟪blk y l, blk v l⟫ = 0) {m : ℕ} (hm : m ≠ 0) :
    ⟪feat i (p4 n) X, fderiv ℝ (feat i (p4 n)) y v⟫ /
        (n * aa n i (p4 n) ^ 2 * 4 * Tcorr i X y ^ 3) * Tnode i X y ^ m =
      Ccut i X * Ccut i y * fderiv ℝ (fun y' : Point (dn n) => Tcorr i X y') y v *
        Tcorr i X y ^ m := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = fderiv ℝ (fun y' : Point (dn n) => Tcorr i X y') y v := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Tcorr i X y := ⟨_, rfl⟩
  have h1 := inner_feat_fderiv_tangential i (p4 n) X hv
  have e4 : (((p4 n).1 : ℕ) : ℝ) = 4 := by norm_num [p4]
  have e3 : (p4 n).1 - 1 = 3 := rfl
  rw [e4, e3, ← hD, ← hT] at h1
  rw [h1, ← hD, ← hT]
  have ha : aa n i (p4 n) ≠ 0 := (aa_pos n i (p4 n)).ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  unfold Tnode
  by_cases hC : 0 < Ccut i X * Ccut i y
  · rw [if_pos hC, ← hT]
    by_cases hT0 : T = 0
    · rw [hT0, zero_pow hm]
      ring
    · have hden : (n : ℝ) * aa n i (p4 n) ^ 2 * 4 * T ^ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hn' (pow_ne_zero 2 ha)) (by norm_num))
          (pow_ne_zero 3 hT0)
      rw [mul_div_cancel_left₀ _ hden]
  · have h0 : Ccut i X * Ccut i y = 0 :=
      le_antisymm (not_lt.1 hC) (mul_nonneg (Ccut_nonneg i X) (Ccut_nonneg i y))
    rw [if_neg hC, zero_pow hm, h0]
    ring

/-- The coefficients of the fresh part at the end of the replay. -/
noncomputable def betaCoef (A : FieldAlg n O q) (i : Lvl n) (z : O × Replies n q) : Cf n q :=
  (replay A z.1 i z.2 (allSteps i q) (core0 n q)).2.1
    (replay A z.1 i z.2 (allSteps i q) (core0 n q)).2.2.1

/-- **The coefficient `B_t` of Theorem 6**, a function of the seed and the replies. -/
noncomputable def Bcoef (A : FieldAlg n O q) (i : Lvl n) (t : Fin q) (z : O × Replies n q) : ℝ :=
  ⟪feat i (p4 n) (A.out z), fderiv ℝ (feat i (p4 n)) (A.query t z) (betaCoef A i z t)⟫ /
    (n * aa n i (p4 n) ^ 2 * 4 * Tcorr i (A.out z) (A.query t z) ^ 3)

section Error

variable (A : FieldAlg n O q) (i : Lvl n)

/-- The fresh part pairs with a feature through the coefficients. -/
lemma inner_lift_feat (hn : 0 < n) (w : O) (r : Replies n q) (β : Cf n q)
    (hβ : ∀ (a : Fin q) (l : Lvl n), ⟪blk (A.query a (w, r)) l, blk (β a) l⟫ = 0) (p : Deg n)
    (X : Point (dn n)) :
    ⟪lift A w i r β, feat i p X⟫ = n * aa n i p ^ 2 * (p.1 * ∑ a : Fin q,
      ⟪feat i (p4 n) X, fderiv ℝ (feat i (p4 n)) (A.query a (w, r)) (β a)⟫ /
          (n * aa n i (p4 n) ^ 2 * 4 * Tcorr i X (A.query a (w, r)) ^ 3) *
        Tnode i X (A.query a (w, r)) ^ (p.1 - 1)) := by
  have hm : p.1 - 1 ≠ 0 := by
    have := four_le_deg p
    omega
  unfold lift
  rw [sum_inner, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Bcoef_core i hn X (hβ a) hm, real_inner_comm, inner_feat_fderiv_featLevel,
    inner_feat_fderiv_tangential i p X (hβ a)]
  ring

/-- **The error of the energy.** -/
theorem energy_error (hn : 0 < n) (ξ : Coef n) (w : O) (p : Deg n)
    {s : (Replies n q × ℝ × Unit) × Coef n × (Coef n →L[ℝ] Coef n)}
    (hs : s = (fieldMachine A w i (fun _ _ _ _ _ => ())).run ξ (allSteps i q)
      ((0, 0, ()), 0, ContinuousLinearMap.id ℝ (Coef n))) :
    |energy ξ i p (A.output (field ξ i) w) -
        (p.1 : ℝ) * ∑ t : Fin q, Bcoef A i t (w, A.replies (field ξ i) w) *
          Tnode i (A.output (field ξ i) w) (A.queries (field ξ i) w t) ^ (p.1 - 1)| ≤
      (Real.sqrt s.1.2.1 * ‖feat i p (A.output (field ξ i) w)‖ +
        |⟪ξ - s.2.1, feat i p (A.output (field ξ i) w)⟫|) / (n * aa n i p ^ 2) := by
  obtain ⟨r, hr⟩ : ∃ r : Replies n q, r = A.replies (field ξ i) w := ⟨_, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ cs : CoreSt n q, cs = replay A w i r (allSteps i q) (core0 n q) :=
    ⟨_, rfl⟩
  have hrel : Rel s cs := by
    rw [hs, hcs, hr]
    exact run_core A w i _ ξ ()
  obtain ⟨⟨N, S, hL⟩, _⟩ := replay_all A w i r
  rw [← hcs] at hL
  obtain ⟨e1, e2, _⟩ := hrel
  obtain ⟨X, hX⟩ : ∃ X : Point (dn n), X = A.output (field ξ i) w := ⟨_, rfl⟩
  have hXr : X = A.out (w, r) := by
    subst hX
    subst hr
    rfl
  obtain ⟨β, hβ⟩ : ∃ β : Cf n q, β = cs.2.1 cs.2.2.1 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Coef n, σ = cs.2.2.1 - lift A w i r β := ⟨_, rfl⟩
  have hσn : ‖σ‖ ≤ Real.sqrt s.1.2.1 := by
    have h1 : ‖σ‖ ^ 2 ≤ s.1.2.1 := by
      rw [e1, hσ, hβ]
      exact hL.seen
    exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
  have hc : (0 : ℝ) < n * aa n i p ^ 2 := mul_pos (Nat.cast_pos.2 hn) (pow_pos (aa_pos n i p) 2)
  -- the three parts of `⟨ξ, Φ_{i,p}(X)⟩`
  have hsplit : ⟪ξ, feat i p X⟫ =
      ⟪lift A w i r β, feat i p X⟫ + ⟪σ, feat i p X⟫ + ⟪ξ - s.2.1, feat i p X⟫ := by
    have e : ξ = lift A w i r β + σ + (ξ - s.2.1) := by
      rw [hσ, e2]
      abel
    conv_lhs => rw [e]
    rw [inner_add_left, inner_add_left]
  have hfresh := inner_lift_feat A i hn w r β (fun a l => by rw [hβ]; exact hL.tang _ a l) p X
  have hB : ∀ t : Fin q,
      Bcoef A i t (w, r) * Tnode i X (A.queries (field ξ i) w t) ^ (p.1 - 1) =
        ⟪feat i (p4 n) X, fderiv ℝ (feat i (p4 n)) (A.query t (w, r)) (β t)⟫ /
            (n * aa n i (p4 n) ^ 2 * 4 * Tcorr i X (A.query t (w, r)) ^ 3) *
          Tnode i X (A.query t (w, r)) ^ (p.1 - 1) := by
    intro t
    rw [hXr, hβ, hcs, hr]
    rfl
  have hid : energy ξ i p X - (p.1 : ℝ) * ∑ t : Fin q, Bcoef A i t (w, r) *
        Tnode i X (A.queries (field ξ i) w t) ^ (p.1 - 1) =
      (⟪σ, feat i p X⟫ + ⟪ξ - s.2.1, feat i p X⟫) / (n * aa n i p ^ 2) := by
    simp_rw [hB]
    unfold energy fieldp
    rw [hsplit, hfresh, add_assoc, add_div, mul_div_cancel_left₀ _ hc.ne']
    ring
  rw [← hX, ← hr, hid, abs_div, abs_of_pos hc, div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hc.le)
  have h1 : |⟪σ, feat i p X⟫| ≤ Real.sqrt s.1.2.1 * ‖feat i p X‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hσn (norm_nonneg _))
  have h2 : |⟪σ, feat i p X⟫ + ⟪ξ - s.2.1, feat i p X⟫| ≤
      |⟪σ, feat i p X⟫| + |⟪ξ - s.2.1, feat i p X⟫| :=
    abs_le.2 ⟨by linarith [neg_abs_le ⟪σ, feat i p X⟫, neg_abs_le ⟪ξ - s.2.1, feat i p X⟫],
      by linarith [le_abs_self ⟪σ, feat i p X⟫, le_abs_self ⟪ξ - s.2.1, feat i p X⟫]⟩
  linarith

end Error

end SampQueryLB.Dev.Energy

end

-- ==================== P2M.SampQueryLB.Energy.Meas ====================

section

/-!
# Measurability for Theorem 6

Zhou, Suzuki, arXiv:2611.05813, Theorem 6 (p. 34): the coefficients `B_t` are measurable functions
of the seed and the replies.

* The replay is measurable jointly in the seed, the replies and the state (`measurable_replay`):
  every update is built from inner products, norms, inverses and the rank-one operators.
* `measurable_Bcoef`: the coefficients are measurable.
* `measurable_replies`: the replies of the field oracle are measurable in the coefficients and the
  seed.
* `measurableSet_bad`: the event of Theorem 6 is measurable.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal ContDiff

namespace SampQueryLB.Dev.Energy

open SampQueryLB.WarmSLC OAI.LogConcaveSampling SampQueryLB.Dev.Gauss SampQueryLB.Dev.Tensor
  SampQueryLB.Dev

variable {n : ℕ} {O : Type} [MeasurableSpace O] {q : ℕ}

/-! ## The directions, jointly in the seed and the replies -/

section Joint

variable (A : FieldAlg n O q)

lemma measurable_Kgen' (t : Fin q) (k : Lvl n) (j : Fin q ⊕ Fin q) :
    Measurable fun z : O × Replies n q => Kgen A z.1 t k j z.2 := by
  rcases j with a | a
  · by_cases h : a ≤ t
    · have e : (fun z : O × Replies n q => Kgen A z.1 t k (Sum.inl a) z.2) =
          fun z => blk (A.query a z) k := by
        funext z
        simp only [Kgen, if_pos h]
      rw [e]
      exact (contDiff_blk k).continuous.measurable.comp (A.query_measurable a)
    · have e : (fun z : O × Replies n q => Kgen A z.1 t k (Sum.inl a) z.2) = fun _ => 0 := by
        funext z
        simp only [Kgen, if_neg h]
      rw [e]
      exact measurable_const
  · by_cases h : a < t
    · have e : (fun z : O × Replies n q => Kgen A z.1 t k (Sum.inr a) z.2) =
          fun z => blk (z.2 a).2 k := by
        funext z
        simp only [Kgen, if_pos h]
      rw [e]
      exact (contDiff_blk k).continuous.measurable.comp
        ((measurable_pi_apply a).comp measurable_snd).snd
    · have e : (fun z : O × Replies n q => Kgen A z.1 t k (Sum.inr a) z.2) = fun _ => 0 := by
        funext z
        simp only [Kgen, if_neg h]
      rw [e]
      exact measurable_const

lemma measurable_PK' (t : Fin q) (k : Lvl n) :
    Measurable fun z : O × Replies n q => PK A z.1 t k z.2 := by
  have h := measurable_foldl_Qstep
    ((kIdx q).map fun j => fun z : O × Replies n q => Kgen A z.1 t k j z.2)
    (fun f hf => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hf
      exact measurable_Kgen' A t k j)
    (fun _ : O × Replies n q => ContinuousLinearMap.id ℝ (Point n)) measurable_const
  have e : (fun z : O × Replies n q => PK A z.1 t k z.2) = fun z =>
      (((kIdx q).map fun j => fun z : O × Replies n q => Kgen A z.1 t k j z.2).map
        fun f => f z).foldl Qstep (ContinuousLinearMap.id ℝ (Point n)) := by
    funext z
    unfold PK projOut Klist
    rw [List.map_map]
    rfl
  rw [e]
  exact h

lemma measurable_freshDir' (t : Fin q) (k : Lvl n) (c : Fin n) :
    Measurable fun z : O × Replies n q => freshDir A z.1 t k c z.2 := by
  unfold freshDir
  exact (emb k).continuous.measurable.comp
    (measurable_clm_apply.comp ((measurable_PK' A t k).prodMk measurable_const))

lemma measurable_fvec' (i : Lvl n) (ι : Inst n q) :
    Measurable fun z : O × Replies n q => fvec A z.1 i ι z.2 := by
  cases ι with
  | fresh t k c =>
    have e : (fun z : O × Replies n q => fvec A z.1 i (Inst.fresh t k c) z.2) =
        fun z => fderiv ℝ (featLevel i) (A.query t z) (freshDir A z.1 t k c z.2) := rfl
    rw [e]
    exact (continuous_fderiv_apply i).measurable.comp
      ((A.query_measurable t).prodMk (measurable_freshDir' A t k c))
  | value t =>
    exact (continuous_featLevel i).measurable.comp (A.query_measurable t)
  | seen t k j =>
    have hv : Measurable fun z : O × Replies n q => emb k (Kgen A z.1 t k j z.2) :=
      (emb k).continuous.measurable.comp (measurable_Kgen' A t k j)
    have e : (fun z : O × Replies n q => fvec A z.1 i (Inst.seen t k j) z.2) =
        fun z => fderiv ℝ (featLevel i) (A.query t z) (emb k (Kgen A z.1 t k j z.2)) := rfl
    rw [e]
    exact (continuous_fderiv_apply i).measurable.comp ((A.query_measurable t).prodMk hv)
  | close t => exact measurable_const

lemma measurable_readVal' (ι : Inst n q) :
    Measurable fun z : O × Replies n q => readVal A z.1 z.2 ι := by
  have hr : ∀ t : Fin q, Measurable fun z : O × Replies n q => z.2 t := fun t =>
    (measurable_pi_apply t).comp measurable_snd
  cases ι with
  | fresh t k c => exact (hr t).snd.inner (measurable_freshDir' A t k c)
  | value t => exact (hr t).fst
  | seen t k j =>
    exact (hr t).snd.inner ((emb k).continuous.measurable.comp (measurable_Kgen' A t k j))
  | close t => exact measurable_const

end Joint

/-! ## The updates -/

lemma measurable_clm_apply_cf :
    Measurable fun p : (Coef n →L[ℝ] Cf n q) × Coef n => p.1 p.2 :=
  (continuous_fst.clm_apply continuous_snd).measurable

lemma measurable_single (t : Fin q) :
    Measurable fun d : Point (dn n) => (Pi.single t d : Cf n q) := by
  rw [measurable_pi_iff]
  intro a
  by_cases h : a = t
  · subst h
    simp only [Pi.single_eq_same]
    exact measurable_id
  · simp only [Pi.single_eq_of_ne h]
    exact measurable_const

lemma continuous_rankOne_cf :
    Continuous fun eb : Coef n × Cf n q => (innerSL ℝ eb.1).smulRight eb.2 := by
  have h : (fun eb : Coef n × Cf n q => (innerSL ℝ eb.1).smulRight eb.2) =
      fun eb => (ContinuousLinearMap.smulRightL ℝ (Coef n) (Cf n q) (innerSL ℝ eb.1)) eb.2 := rfl
  rw [h]
  exact ((ContinuousLinearMap.smulRightL ℝ (Coef n) (Cf n q)).continuous.comp
    ((innerSL ℝ (E := Coef n)).continuous.comp continuous_fst)).clm_apply continuous_snd

/-- The arguments of the update of the coefficient operator. -/
abbrev GArg (n q : ℕ) :=
  (Coef n →L[ℝ] Cf n q) × (Coef n →L[ℝ] Coef n) × Coef n × Point (dn n)

lemma measurable_gammaStep (t : Fin q) :
    Measurable fun p : GArg n q => gammaStep p.1 p.2.1 p.2.2.1 t p.2.2.2 := by
  have hb := (measurable_clm_apply (E := Coef n)).comp
    ((measurable_snd.fst : Measurable fun p : GArg n q => p.2.1).prodMk measurable_snd.snd.fst)
  have hΨa := (measurable_clm_apply_cf (n := n) (q := q)).comp
    ((measurable_fst : Measurable fun p : GArg n q => p.1).prodMk measurable_snd.snd.fst)
  have he : Measurable fun p : GArg n q => ‖p.2.1 p.2.2.1‖⁻¹ • p.2.1 p.2.2.1 :=
    hb.norm.inv.smul hb
  have hβ : Measurable fun p : GArg n q =>
      ‖p.2.1 p.2.2.1‖⁻¹ • ((Pi.single t p.2.2.2 : Cf n q) - p.1 p.2.2.1) :=
    hb.norm.inv.smul (((measurable_single t).comp measurable_snd.snd.snd).sub hΨa)
  have h1 := (continuous_rankOne_cf (n := n) (q := q)).measurable.comp (he.prodMk hβ)
  have h2 := (measurable_fst : Measurable fun p : GArg n q => p.1).add h1
  exact h2

section Replay

variable (A : FieldAlg n O q) (i : Lvl n)

lemma measurable_gstep (ι : Inst n q) :
    Measurable fun p : (O × Replies n q) × CoreSt n q =>
      gstep A p.1.1 i p.1.2 ι p.2.2.1 p.2.2.2.2 := by
  cases ι with
  | fresh t k c =>
    have e : (fun p : (O × Replies n q) × CoreSt n q =>
          gstep A p.1.1 i p.1.2 (Inst.fresh t k c) p.2.2.1 p.2.2.2.2) =
        (fun p : GArg n q => gammaStep p.1 p.2.1 p.2.2.1 t p.2.2.2) ∘
          fun p : (O × Replies n q) × CoreSt n q =>
            ((p.2.2.1, p.2.2.2.2, fvec A p.1.1 i (Inst.fresh t k c) p.1.2,
              freshDir A p.1.1 t k c p.1.2) : GArg n q) := rfl
    rw [e]
    have ha := (measurable_fvec' A i (Inst.fresh t k c)).comp
      (measurable_fst : Measurable fun p : (O × Replies n q) × CoreSt n q => p.1)
    have hd := (measurable_freshDir' A t k c).comp
      (measurable_fst : Measurable fun p : (O × Replies n q) × CoreSt n q => p.1)
    have h2 : Measurable fun p : (O × Replies n q) × CoreSt n q =>
        ((p.2.2.1, p.2.2.2.2, fvec A p.1.1 i (Inst.fresh t k c) p.1.2,
          freshDir A p.1.1 t k c p.1.2) : GArg n q) :=
      measurable_snd.snd.fst.prodMk (measurable_snd.snd.snd.snd.prodMk (ha.prodMk hd))
    exact (measurable_gammaStep t).comp h2
  | value t => exact measurable_snd.snd.fst
  | seen t k j => exact measurable_snd.snd.fst
  | close t => exact measurable_snd.snd.fst

lemma measurable_cstep (ι : Inst n q) :
    Measurable fun p : (O × Replies n q) × CoreSt n q => cstep A p.1.1 i p.1.2 ι p.2 := by
  have ha : Measurable fun p : (O × Replies n q) × CoreSt n q => fvec A p.1.1 i ι p.1.2 :=
    (measurable_fvec' A i ι).comp measurable_fst
  have hx : Measurable fun p : (O × Replies n q) × CoreSt n q => readVal A p.1.1 p.1.2 ι :=
    (measurable_readVal' A ι).comp measurable_fst
  have hQa : Measurable fun p : (O × Replies n q) × CoreSt n q =>
      p.2.2.2.2 (fvec A p.1.1 i ι p.1.2) :=
    measurable_clm_apply.comp (measurable_snd.snd.snd.snd.prodMk ha)
  unfold cstep
  refine Measurable.prodMk ?_ (Measurable.prodMk (measurable_gstep A i ι) (Measurable.prodMk ?_ ?_))
  · refine Measurable.ite (MeasurableSet.const _) ?_ measurable_snd.fst
    exact measurable_snd.fst.add
      (((hx.sub (measurable_snd.snd.snd.fst.inner ha)).pow_const 2).div (hQa.norm.pow_const 2))
  · exact measurable_pistep.comp (measurable_snd.snd.snd.fst.prodMk
      (measurable_snd.snd.snd.snd.prodMk (ha.prodMk hx)))
  · exact measurable_Qstep.comp (measurable_snd.snd.snd.snd.prodMk ha)

/-- The replay is measurable in the seed, the replies and the state. -/
lemma measurable_replay : ∀ steps : List (Inst n q),
    Measurable fun p : (O × Replies n q) × CoreSt n q => replay A p.1.1 i p.1.2 steps p.2 := by
  intro steps
  induction steps with
  | nil => exact measurable_snd
  | cons ι rest ih =>
    have h1 : Measurable fun p : (O × Replies n q) × CoreSt n q =>
        ((p.1, cstep A p.1.1 i p.1.2 ι p.2) : (O × Replies n q) × CoreSt n q) :=
      measurable_fst.prodMk (measurable_cstep A i ι)
    exact ih.comp h1

lemma measurable_betaCoef : Measurable (betaCoef A i) := by
  have h0 : Measurable fun z : O × Replies n q =>
      ((z, core0 n q) : (O × Replies n q) × CoreSt n q) := measurable_id.prodMk measurable_const
  have hr := (measurable_replay A i (allSteps i q)).comp h0
  have h1 := (measurable_clm_apply_cf (n := n) (q := q)).comp
    (hr.snd.fst.prodMk hr.snd.snd.fst)
  exact h1

end Replay

/-! ## The coefficients -/

lemma measurable_Tcorr (i : Lvl n) :
    Measurable fun p : Point (dn n) × Point (dn n) => Tcorr i p.1 p.2 := by
  unfold Tcorr
  refine Finset.measurable_prod _ fun k _ => ?_
  have hb1 : Measurable fun p : Point (dn n) × Point (dn n) => blk p.1 k :=
    (contDiff_blk k).continuous.measurable.comp measurable_fst
  have hb2 : Measurable fun p : Point (dn n) × Point (dn n) => blk p.2 k :=
    (contDiff_blk k).continuous.measurable.comp measurable_snd
  exact ((hb1.inner hb2).div (hb1.norm.mul hb2.norm)).pow_const _

lemma measurable_Tnode (i : Lvl n) :
    Measurable fun p : Point (dn n) × Point (dn n) => Tnode i p.1 p.2 := by
  unfold Tnode
  have hC1 : Measurable fun p : Point (dn n) × Point (dn n) => Ccut i p.1 :=
    (contDiff_Ccut i).continuous.measurable.comp measurable_fst
  have hC2 : Measurable fun p : Point (dn n) × Point (dn n) => Ccut i p.2 :=
    (contDiff_Ccut i).continuous.measurable.comp measurable_snd
  exact Measurable.ite (measurableSet_lt measurable_const (hC1.mul hC2)) (measurable_Tcorr i)
    measurable_const

/-- **The coefficients `B_t` are measurable.** -/
theorem measurable_Bcoef (A : FieldAlg n O q) (i : Lvl n) (t : Fin q) :
    Measurable (Bcoef A i t) := by
  have hX := (contDiff_feat i (p4 n)).continuous.measurable.comp A.out_measurable
  have hcont : Continuous fun p : Point (dn n) × Point (dn n) =>
      fderiv ℝ (feat i (p4 n)) p.1 p.2 :=
    (((contDiff_feat i (p4 n)).continuous_fderiv (by simp)).comp continuous_fst).clm_apply
      continuous_snd
  have hβt := (measurable_pi_apply t).comp (measurable_betaCoef A i)
  have hD := hcont.measurable.comp ((A.query_measurable t).prodMk hβt)
  have hT := (measurable_Tcorr i).comp (A.out_measurable.prodMk (A.query_measurable t))
  have h := (hX.inner hD).div
    ((measurable_const (a := (n : ℝ) * aa n i (p4 n) ^ 2 * 4)).mul (hT.pow_const 3))
  exact h

/-! ## The replies and the event of Theorem 6 -/

section Event

variable (A : FieldAlg n O q) (i : Lvl n)

/-- The replies of the field oracle are measurable in the coefficients and the seed. -/
theorem measurable_replies :
    Measurable fun z : Coef n × O => A.replies (field z.1 i) z.2 := by
  have hcomp : ∀ t : Fin q, Measurable fun p : (Coef n × O) × Replies n q =>
      replyOf i p.1.1 (A.query t (p.1.2, p.2)) := by
    intro t
    have hc : Measurable fun p : Coef n × Point (dn n) => replyOf i p.1 p.2 :=
      (continuous_replyOf i).measurable
    have h2 : Measurable fun p : (Coef n × O) × Replies n q =>
        ((p.1.1, A.query t (p.1.2, p.2)) : Coef n × Point (dn n)) :=
      measurable_fst.fst.prodMk
        ((A.query_measurable t).comp (measurable_fst.snd.prodMk measurable_snd))
    have e : (fun p : (Coef n × O) × Replies n q => replyOf i p.1.1 (A.query t (p.1.2, p.2))) =
        (fun p : Coef n × Point (dn n) => replyOf i p.1 p.2) ∘
          fun p : (Coef n × O) × Replies n q =>
            ((p.1.1, A.query t (p.1.2, p.2)) : Coef n × Point (dn n)) := rfl
    rw [e]
    exact hc.comp h2
  have hstep : Measurable fun p : (Coef n × O) × Replies n q =>
      (fun t => replyOf i p.1.1 (A.query t (p.1.2, p.2)) : Replies n q) :=
    measurable_pi_iff.2 hcomp
  have hiter : ∀ m : ℕ, Measurable fun z : Coef n × O =>
      ((fun (r : Replies n q) (t : Fin q) => (field z.1 i (A.query t (z.2, r)),
        gradient (field z.1 i) (A.query t (z.2, r))))^[m] 0 : Replies n q) := by
    intro m
    induction m with
    | zero => exact measurable_const
    | succ m ih =>
      have e : (fun z : Coef n × O =>
            ((fun (r : Replies n q) (t : Fin q) => (field z.1 i (A.query t (z.2, r)),
              gradient (field z.1 i) (A.query t (z.2, r))))^[m + 1] 0 : Replies n q)) =
          (fun p : (Coef n × O) × Replies n q =>
            (fun t => replyOf i p.1.1 (A.query t (p.1.2, p.2)) : Replies n q)) ∘
          fun z : Coef n × O => (z,
            ((fun (r : Replies n q) (t : Fin q) => (field z.1 i (A.query t (z.2, r)),
              gradient (field z.1 i) (A.query t (z.2, r))))^[m] 0 : Replies n q)) := by
        funext z
        exact Function.iterate_succ_apply' _ _ _
      rw [e]
      exact hstep.comp (measurable_id.prodMk ih)
  exact hiter q

/-- **The event of Theorem 6 is measurable.** -/
theorem measurableSet_bad (c : ℝ) :
    MeasurableSet {z : Coef n × O | ¬ ∀ p : Deg n,
      |energy z.1 i p (A.output (field z.1 i) z.2) -
          (p.1 : ℝ) * ∑ t : Fin q, Bcoef A i t (z.2, A.replies (field z.1 i) z.2) *
            Tnode i (A.output (field z.1 i) z.2) (A.queries (field z.1 i) z.2 t) ^
              (p.1 - 1)| ≤ c} := by
  have hzr : Measurable fun z : Coef n × O =>
      ((z.2, A.replies (field z.1 i) z.2) : O × Replies n q) :=
    measurable_snd.prodMk (measurable_replies A i)
  have hout : Measurable fun z : Coef n × O => A.output (field z.1 i) z.2 :=
    A.out_measurable.comp hzr
  have hqry : ∀ t : Fin q, Measurable fun z : Coef n × O => A.queries (field z.1 i) z.2 t :=
    fun t => (A.query_measurable t).comp hzr
  have hF : ∀ p : Deg n, Measurable fun z : Coef n × O =>
      energy z.1 i p (A.output (field z.1 i) z.2) -
        (p.1 : ℝ) * ∑ t : Fin q, Bcoef A i t (z.2, A.replies (field z.1 i) z.2) *
          Tnode i (A.output (field z.1 i) z.2) (A.queries (field z.1 i) z.2 t) ^ (p.1 - 1) := by
    intro p
    have hE : Measurable fun z : Coef n × O => energy z.1 i p (A.output (field z.1 i) z.2) := by
      unfold energy fieldp
      exact (measurable_fst.inner ((contDiff_feat i p).continuous.measurable.comp hout)).div_const _
    have hS : Measurable fun z : Coef n × O =>
        ∑ t : Fin q, Bcoef A i t (z.2, A.replies (field z.1 i) z.2) *
          Tnode i (A.output (field z.1 i) z.2) (A.queries (field z.1 i) z.2 t) ^ (p.1 - 1) :=
      Finset.measurable_sum _ fun t _ => ((measurable_Bcoef A i t).comp hzr).mul
        (((measurable_Tnode i).comp (hout.prodMk (hqry t))).pow_const _)
    exact hE.sub (measurable_const.mul hS)
  have hp : ∀ p : Deg n, MeasurableSet {z : Coef n × O |
      |energy z.1 i p (A.output (field z.1 i) z.2) -
        (p.1 : ℝ) * ∑ t : Fin q, Bcoef A i t (z.2, A.replies (field z.1 i) z.2) *
          Tnode i (A.output (field z.1 i) z.2) (A.queries (field z.1 i) z.2 t) ^
            (p.1 - 1)| ≤ c} := fun p =>
    measurableSet_le (continuous_abs.measurable.comp (hF p)) measurable_const
  have h2 := (MeasurableSet.iInter hp).compl
  have e : {z : Coef n × O | ¬ ∀ p : Deg n,
      |energy z.1 i p (A.output (field z.1 i) z.2) -
        (p.1 : ℝ) * ∑ t : Fin q, Bcoef A i t (z.2, A.replies (field z.1 i) z.2) *
          Tnode i (A.output (field z.1 i) z.2) (A.queries (field z.1 i) z.2 t) ^
            (p.1 - 1)| ≤ c} = (Set.iInter fun p : Deg n => {z : Coef n × O |
      |energy z.1 i p (A.output (field z.1 i) z.2) -
        (p.1 : ℝ) * ∑ t : Fin q, Bcoef A i t (z.2, A.replies (field z.1 i) z.2) *
          Tnode i (A.output (field z.1 i) z.2) (A.queries (field z.1 i) z.2 t) ^
            (p.1 - 1)| ≤ c})ᶜ := by
    refine Set.ext fun z => ?_
    rw [Set.mem_compl_iff, Set.mem_iInter]
    exact Iff.rfl
  rw [e]
  exact h2

end Event

end SampQueryLB.Dev.Energy

end

-- ==================== P2M.SampQueryLB.Gauss.Tails ====================

section

/-!
# One-dimensional Gaussian tails and an exponential moment

Used for the two error terms of Theorem 6 of Zhou, Suzuki, arXiv:2611.05813 (p. 38): the
unobserved part is a centred Gaussian variable (Corollary 3.6), and the seen part is a sum of
squares of standard Gaussian innovations (Lemma 3.7).

* `gaussianReal_abs_ge_le`: `P(|x| ≥ s) ≤ 2 e^{−s²/(2v)}` under `N(0, v)`;
* `lintegral_exp_sq_div_gaussianReal`: `∫ e^{(x−μ)²/(4v)} dN(μ, v) = √2`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

lemma hasSubgaussianMGF_gaussianReal (v : ℝ≥0) :
    HasSubgaussianMGF (fun x : ℝ => x) v (gaussianReal 0 v) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by
    rw [mgf_gaussianReal (μ := 0) (v := v) (by simp)]
    simp

/-- `P(|x| ≥ s) ≤ 2 e^{−s²/(2v)}` under `N(0, v)`. -/
lemma gaussianReal_abs_ge_le (v : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    gaussianReal 0 v {x : ℝ | s ≤ |x|} ≤ ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * v))) := by
  have h1 := (hasSubgaussianMGF_gaussianReal v).measure_ge_le hs
  have h2 := (hasSubgaussianMGF_gaussianReal v).neg.measure_ge_le hs
  have hsub : {x : ℝ | s ≤ |x|} ⊆ {x : ℝ | s ≤ x} ∪ {x : ℝ | s ≤ (-fun x : ℝ => x) x} := by
    intro x hx
    have hx' : s ≤ |x| := hx
    rcases le_abs.1 hx' with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc gaussianReal 0 v {x : ℝ | s ≤ |x|}
      ≤ gaussianReal 0 v ({x : ℝ | s ≤ x} ∪ {x : ℝ | s ≤ (-fun x : ℝ => x) x}) :=
        measure_mono hsub
    _ ≤ gaussianReal 0 v {x : ℝ | s ≤ x} + gaussianReal 0 v {x : ℝ | s ≤ (-fun x : ℝ => x) x} :=
        measure_union_le _ _
    _ = ENNReal.ofReal ((gaussianReal 0 v).real {x : ℝ | s ≤ x}) +
          ENNReal.ofReal ((gaussianReal 0 v).real {x : ℝ | s ≤ (-fun x : ℝ => x) x}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-s ^ 2 / (2 * v))) +
          ENNReal.ofReal (Real.exp (-s ^ 2 / (2 * v))) :=
        add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * v))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

/-- `∫ e^{(x−μ)²/(4v)} dN(μ, v) = √2`. -/
lemma lintegral_exp_sq_div_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((x - μ) ^ 2 / (4 * v))) ∂(gaussianReal μ v) =
      ENNReal.ofReal (Real.sqrt 2) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hb : (0 : ℝ) < 1 / (4 * v) := by positivity
  rw [lintegral_gaussianReal_eq μ hv]
  have h1 : ∀ x : ℝ, gaussianPDF μ v x * ENNReal.ofReal (Real.exp ((x - μ) ^ 2 / (4 * v))) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (-(1 / (4 * v)) * (x - μ) ^ 2)) := by
    intro x
    show ENNReal.ofReal (gaussianPDFReal μ v x) * _ = _
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
    congr 1
    simp only
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h1]
  have hint : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (-(1 / (4 * v)) * (x - μ) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hb).comp_sub_right μ).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => by positivity)]
  congr 1
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(1 / (4 * v)) * x ^ 2)) μ,
    integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  have hpi := Real.pi_pos
  field_simp
  ring

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Energy.Seen ====================

section

/-!
# The energy of the seen steps

Zhou, Suzuki, arXiv:2611.05813, Lemma 3.7 (predictable projections, p. 18), in the form used for
Theorem 6: the squared innovations of the seen steps are accumulated in the auxiliary state, and
each nondegenerate seen step multiplies the exponential moment `E e^{s₂/4}` by `√2`. Hence
`E e^{s₂/4} ≤ 2^{D/2}` along the chain, where `D` is the number of seen instructions.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace SampQueryLB.Dev.Energy

open SampQueryLB.WarmSLC OAI.LogConcaveSampling SampQueryLB.Dev.Gauss SampQueryLB.Dev.Tensor

variable {n : ℕ} {O : Type} [MeasurableSpace O] {q : ℕ} {X : Type*}

/-- The number of seen instructions in a list. -/
def seenCount (steps : List (Inst n q)) : ℕ := (steps.filter fun ι => isSeen ι).length

lemma seenCount_cons_seen {ι : Inst n q} (h : isSeen ι = true) (rest : List (Inst n q)) :
    seenCount (ι :: rest) = seenCount rest + 1 := by
  simp [seenCount, h]

lemma seenCount_cons_not {ι : Inst n q} (h : isSeen ι = false) (rest : List (Inst n q)) :
    seenCount (ι :: rest) = seenCount rest := by
  simp [seenCount, h]

/-- **The exponential moment of the seen energy.** -/
theorem chain_exp_s2_le (A : FieldAlg n O q) (w : O) (i : Lvl n)
    (xaux : Inst n q → Replies n q × ℝ × X → Coef n → (Coef n →L[ℝ] Coef n) → ℝ → X) :
    ∀ (steps : List (Inst n q)) (s : (Replies n q × ℝ × X) × Coef n × (Coef n →L[ℝ] Coef n)),
      (fieldMachine A w i xaux).chain (fun s => ENNReal.ofReal (Real.exp (s.1.2.1 / 4))) steps s ≤
        ENNReal.ofReal (Real.sqrt 2 ^ seenCount steps * Real.exp (s.1.2.1 / 4)) := by
  intro steps
  induction steps with
  | nil =>
    intro s
    simp [Machine.chain, seenCount]
  | cons ι rest ih =>
    intro s
    obtain ⟨a, ha⟩ : ∃ a : Coef n, a = fvec A w i ι s.1.1 := ⟨_, rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = ⟪s.2.1, a⟫ := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ‖s.2.2 a‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt 2 ^ seenCount rest := ⟨_, rfl⟩
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    have hs2 : ∀ x : ℝ, ((fieldMachine A w i xaux).step ι x s).1.2.1 =
        if isSeen ι then s.1.2.1 + (x - μ) ^ 2 / V else s.1.2.1 := by
      intro x
      rw [hμ, hV, ha]
      rfl
    have hchain : (fieldMachine A w i xaux).chain
        (fun s => ENNReal.ofReal (Real.exp (s.1.2.1 / 4))) (ι :: rest) s =
        ∫⁻ x, (fieldMachine A w i xaux).chain
          (fun s => ENNReal.ofReal (Real.exp (s.1.2.1 / 4))) rest
            ((fieldMachine A w i xaux).step ι x s) ∂(gaussianReal μ (Real.toNNReal V)) := by
      rw [hμ, hV, ha]
      rfl
    rw [hchain]
    have hle : ∀ x : ℝ, (fieldMachine A w i xaux).chain
        (fun s => ENNReal.ofReal (Real.exp (s.1.2.1 / 4))) rest
          ((fieldMachine A w i xaux).step ι x s) ≤
        ENNReal.ofReal (c * Real.exp ((if isSeen ι then s.1.2.1 + (x - μ) ^ 2 / V
          else s.1.2.1) / 4)) := by
      intro x
      have h := ih ((fieldMachine A w i xaux).step ι x s)
      rw [hs2 x, ← hc] at h
      exact h
    refine (lintegral_mono hle).trans ?_
    by_cases hseen : isSeen ι = true
    · rw [seenCount_cons_seen hseen, pow_succ, ← hc]
      simp only [hseen, if_true]
      by_cases hV0 : V = 0
      · rw [hV0]
        simp only [Real.toNNReal_zero, gaussianReal_zero_var, div_zero, add_zero]
        rw [lintegral_dirac]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
          exact Real.sqrt_le_sqrt (by norm_num)
        have h3 : 0 ≤ c * Real.exp (s.1.2.1 / 4) := mul_nonneg hc0 (Real.exp_pos _).le
        nlinarith
      · have hVpos : 0 < V := by
          rw [hV] at hV0 ⊢
          exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hV0)
        have hv : Real.toNNReal V ≠ 0 := by
          rw [ne_eq, Real.toNNReal_eq_zero, not_le]
          exact hVpos
        have hcv : ((Real.toNNReal V : ℝ≥0) : ℝ) = V := Real.coe_toNNReal _ hVpos.le
        have hsplit : ∀ x : ℝ, ENNReal.ofReal (c * Real.exp ((s.1.2.1 + (x - μ) ^ 2 / V) / 4)) =
            ENNReal.ofReal (c * Real.exp (s.1.2.1 / 4)) *
              ENNReal.ofReal (Real.exp ((x - μ) ^ 2 / (4 * (Real.toNNReal V : ℝ≥0)))) := by
          intro x
          rw [← ENNReal.ofReal_mul (mul_nonneg hc0 (Real.exp_pos _).le), hcv, mul_assoc,
            ← Real.exp_add]
          congr 3
          field_simp
        simp_rw [hsplit]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_sq_div_gaussianReal μ hv,
          ← ENNReal.ofReal_mul (mul_nonneg hc0 (Real.exp_pos _).le)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        ring
    · have hseen' : isSeen ι = false := by simpa using hseen
      rw [seenCount_cons_not hseen', ← hc]
      simp only [hseen', Bool.false_eq_true, if_false]
      rw [lintegral_const, measure_univ, mul_one]

end SampQueryLB.Dev.Energy

end

-- ==================== P2M.SampQueryLB.Gauss.Unobs ====================

section

/-!
# The unobserved part of a linear functional

Zhou, Suzuki, arXiv:2611.05813, Corollary 3.6 (p. 18), in the form used for Theorem 6: given the
measurements, the hidden vector is `π + Q G` with a fresh standard Gaussian `G`, and for a vector
`b` determined by the measurements the unobserved part `⟨Q G, b⟩` is a centred Gaussian variable of
variance `‖Q b‖² ≤ ‖b‖²`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `⟨u, G⟩ ∼ N(0, ‖u‖²)` for `G ∼ N(0, I)`. -/
lemma map_inner_stdGaussian (u : E) :
    (stdGaussian E).map (fun G : E => ⟪u, G⟫) = gaussianReal 0 (Real.toNNReal (‖u‖ ^ 2)) := by
  have hfun : (fun G : E => ⟪u, G⟫) = ⇑(innerSL ℝ u) := by
    funext G
    rw [innerSL_apply_apply]
  have hgl : HasGaussianLaw (⇑(innerSL ℝ u)) (stdGaussian E) := by
    have h := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun (innerSL ℝ u)
    simpa using h
  rw [hfun, hgl.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm]

/-- `P(|⟨Q G, b⟩| ≥ s) ≤ 2 e^{−s²/(2B²)}` for an orthogonal projection `Q` and `‖b‖ ≤ B`. -/
lemma stdGaussian_abs_inner_ge_le {Q : E →L[ℝ] E} (hQ : IsOProj Q) (b : E) {B s : ℝ}
    (hb : ‖b‖ ≤ B) (hs : 0 < s) :
    stdGaussian E {G : E | s ≤ |⟪Q G, b⟫|} ≤
      ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * B ^ 2))) := by
  obtain ⟨u, hu⟩ : ∃ u : E, u = Q b := ⟨_, rfl⟩
  have hub : ‖u‖ ≤ B := by
    rw [hu]
    exact (hQ.norm_le b).trans hb
  have hset : {G : E | s ≤ |⟪Q G, b⟫|} = (fun G : E => ⟪u, G⟫) ⁻¹' {x : ℝ | s ≤ |x|} := by
    ext G
    show s ≤ |⟪Q G, b⟫| ↔ s ≤ |⟪u, G⟫|
    rw [hu, hQ.symm G b, real_inner_comm]
  have hmeas : MeasurableSet {x : ℝ | s ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hm : Measurable fun G : E => ⟪u, G⟫ := measurable_const.inner measurable_id
  rw [hset, ← Measure.map_apply hm hmeas, map_inner_stdGaussian]
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
      gaussianReal_zero_var]
    have hnot : (0 : ℝ) ∉ {x : ℝ | s ≤ |x|} := by
      show ¬ s ≤ |(0 : ℝ)|
      rw [abs_zero]
      exact not_le.2 hs
    rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hnot]
    exact bot_le
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hv : ((Real.toNNReal (‖u‖ ^ 2) : ℝ≥0) : ℝ) = ‖u‖ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
    refine (gaussianReal_abs_ge_le _ hs.le).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hv]
    have h1 : ‖u‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hub 2
    have h2 : s ^ 2 / (2 * B ^ 2) ≤ s ^ 2 / (2 * ‖u‖ ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) (by linarith)
    have h3 : -s ^ 2 / (2 * ‖u‖ ^ 2) ≤ -s ^ 2 / (2 * B ^ 2) := by
      rw [neg_div, neg_div]
      linarith
    have h4 := Real.exp_le_exp.2 h3
    linarith

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Energy.Prob ====================

section

/-!
# The probability bound of Theorem 6 for a fixed seed

Zhou, Suzuki, arXiv:2611.05813, Theorem 6 (p. 34), Corollary 3.6 and Lemma 3.7 (p. 18).

For a fixed seed, the final state of the machine is `(r, s₂, π, Q)` and `Ξ = π + Q G` with a fresh
standard Gaussian `G` (`Machine.chain_eq`). Two events are excluded:

* the seen energy is large, `s₂ > 4 (3 m q² + L)`: by `E e^{s₂/4} ≤ 2^{D/2}` and Markov's
  inequality, with `D ≤ q (1 + 2 m q)` seen instructions (`meas_seen_le`);
* the unobserved part is large for some degree, `|⟨Q G, Φ_{i,p}(X)⟩| ≥ 2 √L · √n a_p`: by the
  Gaussian tail and a union bound over the degrees (`meas_unobs_le`).

Here `m = h − i + 1` and `L = log(2P/ζ)`. Outside these events `energy_error` gives the bound of
Theorem 6 with the constant `4` (`prob_fixed_seed`).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal ContDiff

namespace SampQueryLB.Dev.Energy

open SampQueryLB.WarmSLC OAI.LogConcaveSampling SampQueryLB.Dev.Gauss SampQueryLB.Dev.Tensor
  SampQueryLB.Dev

variable {n : ℕ} {O : Type} [MeasurableSpace O] {q : ℕ}

/-! ## Counting -/

lemma seenCount_append (l₁ l₂ : List (Inst n q)) :
    seenCount (l₁ ++ l₂) = seenCount l₁ + seenCount l₂ := by
  unfold seenCount
  rw [List.filter_append, List.length_append]

lemma seenCount_eq_zero {l : List (Inst n q)} (h : ∀ ι ∈ l, isSeen ι = false) :
    seenCount l = 0 := by
  induction l with
  | nil => rfl
  | cons ι rest ih =>
    rw [seenCount_cons_not (h ι List.mem_cons_self),
      ih fun ι' hι' => h ι' (List.mem_cons_of_mem _ hι')]

lemma seenCount_le_length (l : List (Inst n q)) : seenCount l ≤ l.length :=
  List.length_filter_le _ _

lemma length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, h a, List.length_cons]
    ring

lemma length_lvls_le (i : Lvl n) : (lvls n i).length ≤ hh n - i + 1 := by
  have hnd : (lvls n i).Nodup :=
    List.Nodup.filter _ ((List.pairwise_lt_finRange _).imp fun h => ne_of_lt h)
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : (lvls n i).toFinset ⊆ Finset.Ici i := fun k hk =>
    Finset.mem_Ici.2 (mem_lvls.1 (List.mem_toFinset.1 hk))
  have h := Finset.card_le_card hsub
  rw [Fin.card_Ici] at h
  have h2 := i.2
  omega

lemma seenCount_roundSteps_le (i : Lvl n) (t : Fin q) :
    seenCount (roundSteps i t) ≤ 1 + (lvls n i).length * (2 * q) := by
  have h0 : seenCount (freshSteps i t) = 0 := seenCount_eq_zero fun ι hι => by
    obtain ⟨k, c, rfl⟩ := mem_freshSteps hι
    rfl
  have h3 : seenCount ([Inst.close t] : List (Inst n q)) = 0 := seenCount_eq_zero fun ι hι => by
    rw [List.mem_singleton.1 hι]
    rfl
  have h1 := seenCount_le_length (seenSteps i t)
  have h2 : (seenSteps i t).length = 1 + (lvls n i).length * (2 * q) := by
    unfold seenSteps
    rw [List.length_cons, length_flatMap_const _ _ (2 * q) (fun k => by
      rw [List.length_map]
      unfold kIdx
      rw [List.length_append, List.length_map, List.length_map, List.length_finRange]
      omega)]
    omega
  rw [roundSteps_eq', seenCount_append, seenCount_append, h0, h3]
  omega

lemma seenCount_allSteps_le (i : Lvl n) (q : ℕ) :
    seenCount (allSteps i q) ≤ q * (1 + (hh n - i + 1) * (2 * q)) := by
  have hgen : ∀ ts : List (Fin q), seenCount (ts.flatMap (roundSteps i)) ≤
      ts.length * (1 + (hh n - i + 1) * (2 * q)) := by
    intro ts
    induction ts with
    | nil => simp [seenCount]
    | cons t ts ih =>
      rw [List.flatMap_cons, seenCount_append, List.length_cons]
      have h1 := seenCount_roundSteps_le i t
      have h2 : (lvls n i).length * (2 * q) ≤ (hh n - i + 1) * (2 * q) :=
        Nat.mul_le_mul_right _ (length_lvls_le i)
      calc seenCount (roundSteps i t) + seenCount (ts.flatMap (roundSteps i))
          ≤ (1 + (hh n - i + 1) * (2 * q)) + ts.length * (1 + (hh n - i + 1) * (2 * q)) :=
            Nat.add_le_add (h1.trans (Nat.add_le_add_left h2 1)) ih
        _ = (ts.length + 1) * (1 + (hh n - i + 1) * (2 * q)) := by ring
  have h := hgen (List.finRange q)
  rw [List.length_finRange] at h
  exact h

lemma card_deg_le (n : ℕ) : Fintype.card (Deg n) ≤ PP n := by
  rw [Fintype.card_coe]
  have hsub : degs n ⊆ Finset.Icc 1 (PP n) := by
    intro p hp
    unfold degs at hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  omega

/-! ## Arithmetic -/

lemma log_pos_aux {P ζ : ℝ} (hP : 1 ≤ P) (hζ0 : 0 < ζ) (hζ : ζ < 1 / 2) :
    0 < Real.log (2 * P / ζ) ∧ Real.exp (-Real.log (2 * P / ζ)) = ζ / (2 * P) := by
  have hx : 1 < 2 * P / ζ := by
    rw [lt_div_iff₀ hζ0]
    linarith
  refine ⟨Real.log_pos hx, ?_⟩
  rw [Real.exp_neg, Real.exp_log (by linarith), inv_div]

lemma seen_const_le {m L ζ P : ℝ} {q D : ℕ} (hP : 1 ≤ P) (hζ0 : 0 < ζ)
    (hD : (D : ℝ) ≤ 3 * m * (q : ℝ) ^ 2) (hL : Real.exp (-L) = ζ / (2 * P)) :
    Real.sqrt 2 ^ D / Real.exp (4 * (3 * m * (q : ℝ) ^ 2 + L) / 4) ≤ ζ / 2 := by
  have h1 : Real.sqrt 2 ≤ Real.exp 1 := by
    have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h3 := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h4 : Real.sqrt 2 ^ D ≤ Real.exp (D : ℝ) := by
    have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) h1 D
    rw [← Real.exp_nat_mul, mul_one] at h5
    exact h5
  have h6 : Real.exp (D : ℝ) ≤ Real.exp (3 * m * (q : ℝ) ^ 2) := Real.exp_le_exp.2 hD
  have e : 4 * (3 * m * (q : ℝ) ^ 2 + L) / 4 = 3 * m * (q : ℝ) ^ 2 + L := by ring
  rw [e, Real.exp_add, div_mul_eq_div_div, div_eq_mul_inv _ (Real.exp L), ← Real.exp_neg, hL]
  have h10 : Real.sqrt 2 ^ D / Real.exp (3 * m * (q : ℝ) ^ 2) ≤ 1 :=
    (div_le_one (Real.exp_pos _)).2 (h4.trans h6)
  have h11 : ζ / (2 * P) ≤ ζ / 2 :=
    div_le_div_of_nonneg_left hζ0.le (by norm_num) (by linarith)
  have h12 : (0 : ℝ) ≤ ζ / (2 * P) := by positivity
  calc Real.sqrt 2 ^ D / Real.exp (3 * m * (q : ℝ) ^ 2) * (ζ / (2 * P))
      ≤ 1 * (ζ / (2 * P)) := mul_le_mul_of_nonneg_right h10 h12
    _ ≤ ζ / 2 := by rw [one_mul]; exact h11

lemma unobs_const_le {L ζ P : ℝ} {c : ℕ} (hP : 1 ≤ P) (hc : (c : ℝ) ≤ P) (hζ0 : 0 < ζ)
    (hζ : ζ < 1 / 2) (hL : Real.exp (-L) = ζ / (2 * P)) :
    (c : ℝ) * (2 * Real.exp (-(2 * L))) ≤ ζ / 2 := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ζ / (2 * P) := ⟨_, rfl⟩
  have hP0 : 0 < P := by linarith
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxP : x * (2 * P) = ζ := by
    rw [hx]
    exact div_mul_cancel₀ ζ (by positivity)
  have hx4 : x ≤ 1 / 2 := by nlinarith
  have e : Real.exp (-(2 * L)) = x ^ 2 := by
    have e1 : -(2 * L) = ((2 : ℕ) : ℝ) * (-L) := by
      push_cast
      ring
    rw [e1, Real.exp_nat_mul, hL, ← hx]
  rw [e]
  calc (c : ℝ) * (2 * x ^ 2) ≤ P * (2 * x ^ 2) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (x * (2 * P)) * x := by ring
    _ = ζ * x := by rw [hxP]
    _ ≤ ζ * (1 / 2) := mul_le_mul_of_nonneg_left hx4 hζ0.le
    _ = ζ / 2 := by ring

lemma sqrt_M_le {m L : ℝ} (q : ℕ) (hm : 0 ≤ m) (hL : 0 ≤ L) :
    Real.sqrt (4 * (3 * m * (q : ℝ) ^ 2 + L)) ≤ 4 * (Real.sqrt m * q) + 2 * Real.sqrt L := by
  obtain ⟨u, hu0, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ m = u ^ 2 :=
    ⟨Real.sqrt m, Real.sqrt_nonneg m, (Real.sq_sqrt hm).symm⟩
  obtain ⟨v, hv0, rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ L = v ^ 2 :=
    ⟨Real.sqrt L, Real.sqrt_nonneg L, (Real.sq_sqrt hL).symm⟩
  rw [Real.sqrt_sq hu0, Real.sqrt_sq hv0]
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (mul_nonneg hu0 hq) hv0, sq_nonneg (u * q)]

lemma final_bound {err r nf ip N a aMin sn u v : ℝ} {q : ℕ}
    (hE : err ≤ (r * nf + ip) / (N * a ^ 2)) (hr : r ≤ 4 * (u * q) + 2 * v)
    (hnf : nf ≤ sn * a) (hip : ip ≤ 2 * v * (sn * a)) (hsn : sn ^ 2 = N) (hsn0 : 0 < sn)
    (ha : 0 < a) (hmin0 : 0 < aMin) (hmin : aMin ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hnf0 : 0 ≤ nf) :
    err ≤ 4 * (u * q + v) / (sn * aMin) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hB : 0 < sn * a := mul_pos hsn0 ha
  have hN : 0 < N * a ^ 2 := by rw [← hsn]; positivity
  have hbound : (0 : ℝ) ≤ 4 * (u * q) + 2 * v := by positivity
  have h0 : r * nf ≤ (4 * (u * q) + 2 * v) * (sn * a) := by
    by_cases hr0 : 0 ≤ r
    · exact mul_le_mul hr hnf hnf0 hbound
    · have : r * nf ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hr0).le hnf0
      have h' : 0 ≤ (4 * (u * q) + 2 * v) * (sn * a) := mul_nonneg hbound hB.le
      linarith
  have h1 : r * nf + ip ≤ 4 * (u * q + v) * (sn * a) := by linarith
  have h2 : (r * nf + ip) / (N * a ^ 2) ≤ 4 * (u * q + v) * (sn * a) / (N * a ^ 2) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hN.le)
  have h3 : 4 * (u * q + v) * (sn * a) / (N * a ^ 2) = 4 * (u * q + v) / (sn * a) := by
    rw [div_eq_div_iff hN.ne' hB.ne', ← hsn]
    ring
  have h4 : 4 * (u * q + v) / (sn * a) ≤ 4 * (u * q + v) / (sn * aMin) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hmin hsn0.le)
  linarith

/-! ## The machine of Theorem 6 -/

/-- The states of the machine. -/
abbrev TSt (n q : ℕ) := (Replies n q × ℝ × Unit) × Coef n × (Coef n →L[ℝ] Coef n)

/-- The machine of Theorem 6: the field machine without an extra component. -/
noncomputable abbrev tm (A : FieldAlg n O q) (w : O) (i : Lvl n) :
    Machine (Coef n) (Replies n q × ℝ × Unit) (Inst n q) :=
  fieldMachine A w i (fun _ _ _ _ _ => ())

/-- The initial state. -/
noncomputable def st0 (n q : ℕ) : TSt n q := ((0, 0, ()), 0, ContinuousLinearMap.id ℝ (Coef n))

/-- The final state of the run for the hidden coefficients `ξ`. -/
noncomputable def fin (A : FieldAlg n O q) (w : O) (i : Lvl n) (ξ : Coef n) : TSt n q :=
  (tm A w i).run ξ (allSteps i q) (st0 n q)

section Fixed

variable (A : FieldAlg n O q) (w : O) (i : Lvl n)

lemma tm_isMeasurable : (tm A w i).IsMeasurable :=
  fieldMachine_isMeasurable A w i _ fun _ => measurable_const

lemma measurable_fin : Measurable (fin A w i) := by
  have h0 : Measurable fun ξ : Coef n => ((ξ, st0 n q) : Coef n × TSt n q) :=
    measurable_id.prodMk measurable_const
  have h := (Machine.measurable_run (tm_isMeasurable A w i) (allSteps i q)).comp h0
  exact h

lemma st0_add (G : Coef n) : (st0 n q).2.1 + (st0 n q).2.2 G = G := zero_add G

/-- The law of the final state and the hidden coefficients, as a chain. -/
lemma lintegral_fin_eq {Φ : TSt n q × Coef n → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ξ, Φ (fin A w i ξ, ξ) ∂stdGaussian (Coef n) =
      (tm A w i).chain (fun s => ∫⁻ G, Φ (s, s.2.1 + s.2.2 G) ∂stdGaussian (Coef n))
        (allSteps i q) (st0 n q) := by
  have h := Machine.chain_eq (tm_isMeasurable A w i) hΦ (allSteps i q) (st0 n q) IsOProj.id
  rw [h]
  refine lintegral_congr fun G => ?_
  rw [st0_add]
  rfl

/-- **The seen energy.** -/
lemma meas_seen_le (M : ℝ) :
    stdGaussian (Coef n) {ξ : Coef n | M < (fin A w i ξ).1.2.1} ≤
      ENNReal.ofReal (Real.sqrt 2 ^ seenCount (allSteps i q) / Real.exp (M / 4)) := by
  have hf : Measurable fun ξ : Coef n =>
      ENNReal.ofReal (Real.exp ((fin A w i ξ).1.2.1 / 4)) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_fin A w i).fst.snd.fst.div_const 4))
  have hsub : {ξ : Coef n | M < (fin A w i ξ).1.2.1} ⊆
      {ξ : Coef n | ENNReal.ofReal (Real.exp (M / 4)) ≤
        ENNReal.ofReal (Real.exp ((fin A w i ξ).1.2.1 / 4))} := by
    intro ξ hξ
    have h1 : M < (fin A w i ξ).1.2.1 := hξ
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  have hmarkov := meas_ge_le_lintegral_div (μ := stdGaussian (Coef n)) hf.aemeasurable
    (ε := ENNReal.ofReal (Real.exp (M / 4))) (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top
  have hΦ : Measurable fun x : TSt n q × Coef n => ENNReal.ofReal (Real.exp (x.1.1.2.1 / 4)) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_fst.fst.snd.fst.div_const 4))
  have hint : ∫⁻ ξ, ENNReal.ofReal (Real.exp ((fin A w i ξ).1.2.1 / 4)) ∂stdGaussian (Coef n) ≤
      ENNReal.ofReal (Real.sqrt 2 ^ seenCount (allSteps i q)) := by
    have h1 := lintegral_fin_eq A w i hΦ
    have hT : (fun s : TSt n q =>
          ∫⁻ _ : Coef n, ENNReal.ofReal (Real.exp (s.1.2.1 / 4)) ∂stdGaussian (Coef n)) =
        fun s => ENNReal.ofReal (Real.exp (s.1.2.1 / 4)) := by
      funext s
      rw [lintegral_const, measure_univ, mul_one]
    have h2 := chain_exp_s2_le A w i (fun _ _ _ _ _ => ()) (allSteps i q) (st0 n q)
    have e0 : Real.sqrt 2 ^ seenCount (allSteps i q) * Real.exp ((st0 n q).1.2.1 / 4) =
        Real.sqrt 2 ^ seenCount (allSteps i q) := by
      have : (st0 n q).1.2.1 = 0 := rfl
      rw [this, zero_div, Real.exp_zero, mul_one]
    rw [e0] at h2
    calc ∫⁻ ξ, ENNReal.ofReal (Real.exp ((fin A w i ξ).1.2.1 / 4)) ∂stdGaussian (Coef n)
        = (tm A w i).chain (fun s : TSt n q =>
            ∫⁻ _ : Coef n, ENNReal.ofReal (Real.exp (s.1.2.1 / 4)) ∂stdGaussian (Coef n))
            (allSteps i q) (st0 n q) := h1
      _ = (tm A w i).chain (fun s => ENNReal.ofReal (Real.exp (s.1.2.1 / 4)))
            (allSteps i q) (st0 n q) := by rw [hT]
      _ ≤ ENNReal.ofReal (Real.sqrt 2 ^ seenCount (allSteps i q)) := h2
  calc stdGaussian (Coef n) {ξ : Coef n | M < (fin A w i ξ).1.2.1}
      ≤ stdGaussian (Coef n) {ξ : Coef n | ENNReal.ofReal (Real.exp (M / 4)) ≤
          ENNReal.ofReal (Real.exp ((fin A w i ξ).1.2.1 / 4))} := measure_mono hsub
    _ ≤ (∫⁻ ξ, ENNReal.ofReal (Real.exp ((fin A w i ξ).1.2.1 / 4)) ∂stdGaussian (Coef n)) /
          ENNReal.ofReal (Real.exp (M / 4)) := hmarkov
    _ ≤ ENNReal.ofReal (Real.sqrt 2 ^ seenCount (allSteps i q)) /
          ENNReal.ofReal (Real.exp (M / 4)) := ENNReal.div_le_div hint le_rfl
    _ = ENNReal.ofReal (Real.sqrt 2 ^ seenCount (allSteps i q) / Real.exp (M / 4)) :=
        (ENNReal.ofReal_div_of_pos (Real.exp_pos _)).symm

/-- **The unobserved part.** -/
lemma meas_unobs_le (tp : Deg n → ℝ) (htp : ∀ p, 0 < tp p) :
    stdGaussian (Coef n) {ξ : Coef n | ∃ p : Deg n,
        tp p ≤ |⟪ξ - (fin A w i ξ).2.1, feat i p (A.out (w, (fin A w i ξ).1.1))⟫|} ≤
      ENNReal.ofReal (∑ p : Deg n,
        2 * Real.exp (-(tp p) ^ 2 / (2 * (Real.sqrt n * aa n i p) ^ 2))) := by
  -- the event in terms of the final state and the hidden coefficients
  have hg : ∀ p : Deg n, Measurable fun x : TSt n q × Coef n =>
      ⟪x.2 - x.1.2.1, feat i p (A.out (w, x.1.1.1))⟫ := by
    intro p
    have h1 : Measurable fun x : TSt n q × Coef n => ((w, x.1.1.1) : O × Replies n q) :=
      measurable_const.prodMk measurable_fst.fst.fst
    have hX := ((contDiff_feat i p).continuous.measurable.comp A.out_measurable).comp h1
    have h2 : Measurable fun x : TSt n q × Coef n => x.2 - x.1.2.1 :=
      measurable_snd.sub measurable_fst.snd.fst
    exact h2.inner hX
  obtain ⟨T₁, hT₁def⟩ : ∃ T₁ : Set (TSt n q × Coef n), T₁ = Set.iUnion fun p : Deg n =>
      {x : TSt n q × Coef n | tp p ≤ |⟪x.2 - x.1.2.1, feat i p (A.out (w, x.1.1.1))⟫|} :=
    ⟨_, rfl⟩
  have hT₁ : MeasurableSet T₁ := by
    rw [hT₁def]
    exact MeasurableSet.iUnion fun p =>
      measurableSet_le measurable_const (continuous_abs.measurable.comp (hg p))
  have hmem : ∀ x : TSt n q × Coef n, x ∈ T₁ ↔
      ∃ p : Deg n, tp p ≤ |⟪x.2 - x.1.2.1, feat i p (A.out (w, x.1.1.1))⟫| := by
    intro x
    rw [hT₁def, Set.mem_iUnion]
    exact Iff.rfl
  have hΦ : Measurable (T₁.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hT₁
  have hpre : Measurable fun ξ : Coef n => ((fin A w i ξ, ξ) : TSt n q × Coef n) :=
    (measurable_fin A w i).prodMk measurable_id
  have hset : {ξ : Coef n | ∃ p : Deg n,
      tp p ≤ |⟪ξ - (fin A w i ξ).2.1, feat i p (A.out (w, (fin A w i ξ).1.1))⟫|} =
      (fun ξ : Coef n => ((fin A w i ξ, ξ) : TSt n q × Coef n)) ⁻¹' T₁ := by
    refine Set.ext fun ξ => ?_
    rw [Set.mem_preimage, hmem]
    exact Iff.rfl
  have hstart : stdGaussian (Coef n) ((fun ξ : Coef n =>
        ((fin A w i ξ, ξ) : TSt n q × Coef n)) ⁻¹' T₁) =
      ∫⁻ ξ, (T₁.indicator fun _ => (1 : ℝ≥0∞)) (fin A w i ξ, ξ) ∂stdGaussian (Coef n) := by
    rw [← lintegral_indicator_one (hpre hT₁)]
    rfl
  -- the conditional bound at the final state
  have hend : ∀ s : TSt n q, IsOProj s.2.2 →
      ∫⁻ G, (T₁.indicator fun _ => (1 : ℝ≥0∞)) (s, s.2.1 + s.2.2 G) ∂stdGaussian (Coef n) ≤
        ENNReal.ofReal (∑ p : Deg n,
          2 * Real.exp (-(tp p) ^ 2 / (2 * (Real.sqrt n * aa n i p) ^ 2))) := by
    intro s hQ
    have hm' : Measurable fun G : Coef n => ((s, s.2.1 + s.2.2 G) : TSt n q × Coef n) :=
      measurable_const.prodMk (measurable_const.add s.2.2.continuous.measurable)
    have h1 : ∫⁻ G, (T₁.indicator fun _ => (1 : ℝ≥0∞)) (s, s.2.1 + s.2.2 G)
          ∂stdGaussian (Coef n) =
        stdGaussian (Coef n) ((fun G : Coef n =>
          ((s, s.2.1 + s.2.2 G) : TSt n q × Coef n)) ⁻¹' T₁) := by
      rw [← lintegral_indicator_one (hm' hT₁)]
      rfl
    have h2 : (fun G : Coef n => ((s, s.2.1 + s.2.2 G) : TSt n q × Coef n)) ⁻¹' T₁ ⊆
        Set.iUnion fun p : Deg n =>
          {G : Coef n | tp p ≤ |⟪s.2.2 G, feat i p (A.out (w, s.1.1))⟫|} := by
      intro G hG
      obtain ⟨p, hp⟩ := (hmem _).1 hG
      have e : (s.2.1 + s.2.2 G) - s.2.1 = s.2.2 G := add_sub_cancel_left _ _
      refine Set.mem_iUnion.2 ⟨p, ?_⟩
      have hp' : tp p ≤ |⟪(s.2.1 + s.2.2 G) - s.2.1, feat i p (A.out (w, s.1.1))⟫| := hp
      rw [e] at hp'
      exact hp'
    have hnorm : ∀ p : Deg n, ‖feat i p (A.out (w, s.1.1))‖ ≤ Real.sqrt n * aa n i p := by
      intro p
      refine (norm_feat_le i p _).trans ?_
      rw [abs_of_pos (aa_pos n i p), abs_of_nonneg (Ccut_nonneg i _)]
      exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (aa_pos n i p).le)
        (Ccut_le_one i _)
    rw [h1, ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity]
    calc stdGaussian (Coef n) ((fun G : Coef n =>
            ((s, s.2.1 + s.2.2 G) : TSt n q × Coef n)) ⁻¹' T₁)
        ≤ stdGaussian (Coef n) (Set.iUnion fun p : Deg n =>
            {G : Coef n | tp p ≤ |⟪s.2.2 G, feat i p (A.out (w, s.1.1))⟫|}) := measure_mono h2
      _ ≤ ∑ p : Deg n, stdGaussian (Coef n)
            {G : Coef n | tp p ≤ |⟪s.2.2 G, feat i p (A.out (w, s.1.1))⟫|} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ p : Deg n, ENNReal.ofReal
            (2 * Real.exp (-(tp p) ^ 2 / (2 * (Real.sqrt n * aa n i p) ^ 2))) :=
          Finset.sum_le_sum fun p _ => stdGaussian_abs_inner_ge_le hQ _ (hnorm p) (htp p)
  rw [hset, hstart, lintegral_fin_eq A w i hΦ]
  have hmono := Machine.chain_mono_inv (tm A w i) (fun _ s => IsOProj s.2.2)
    (fun ι rest s x h _ => h.step _)
    (T := fun s => ∫⁻ G, (T₁.indicator fun _ => (1 : ℝ≥0∞)) (s, s.2.1 + s.2.2 G)
      ∂stdGaussian (Coef n))
    (T' := fun _ => ENNReal.ofReal (∑ p : Deg n,
      2 * Real.exp (-(tp p) ^ 2 / (2 * (Real.sqrt n * aa n i p) ^ 2))))
    hend (allSteps i q) (st0 n q) IsOProj.id
  rw [Machine.chain_const] at hmono
  exact hmono

end Fixed

/-! ## The bound for a fixed seed -/

/-- **Theorem 6 for a fixed seed.** -/
theorem prob_fixed_seed (hn : 0 < n) (hq : 1 ≤ q) (A : FieldAlg n O q) (i : Lvl n) (w : O)
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ : ζ < 1 / 2) :
    stdGaussian (Coef n) {ξ : Coef n | ¬ ∀ p : Deg n,
      |energy ξ i p (A.output (field ξ i) w) -
          (p.1 : ℝ) * ∑ t : Fin q, Bcoef A i t (w, A.replies (field ξ i) w) *
            Tnode i (A.output (field ξ i) w) (A.queries (field ξ i) w t) ^ (p.1 - 1)| ≤
        4 * (Real.sqrt ((hh n - i + 1 : ℕ) : ℝ) * q + Real.sqrt (Real.log (2 * PP n / ζ))) /
          (Real.sqrt n * aMin n i)} ≤ ENNReal.ofReal ζ := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((hh n - i + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (2 * PP n / ζ) := ⟨_, rfl⟩
  rw [← hm, ← hL]
  have hm1 : 1 ≤ m := by
    rw [hm]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (hh n - i))
  have hP1 : (1 : ℝ) ≤ PP n := by
    rw [PP_cast]
    exact one_le_pow₀ (by linarith [QQ_two_le n])
  obtain ⟨hL0, hLe⟩ := log_pos_aux hP1 hζ0 hζ
  rw [← hL] at hL0 hLe
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨sn, hsn⟩ : ∃ sn : ℝ, sn = Real.sqrt n := ⟨_, rfl⟩
  have hsn0 : 0 < sn := by
    rw [hsn]
    exact Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hsn2 : sn ^ 2 = (n : ℝ) := by
    rw [hsn]
    exact Real.sq_sqrt (Nat.cast_nonneg n)
  rw [← hsn]
  have hamin0 : 0 < aMin n i := by
    have hQ := QQ_two_le n
    exact lt_of_lt_of_le (one_div_pos.2 (pow_pos (by linarith) _)) (aMin_ge n i)
  have hamin : ∀ p : Deg n, aMin n i ≤ aa n i p := fun p =>
    ciInf_le (Set.finite_range _).bddBelow p
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ, Mb = 4 * (3 * m * (q : ℝ) ^ 2 + L) := ⟨_, rfl⟩
  obtain ⟨tp, htpdef⟩ : ∃ tp : Deg n → ℝ, tp = fun p => 2 * Real.sqrt L * (sn * aa n i p) :=
    ⟨_, rfl⟩
  have htp : ∀ p, 0 < tp p := by
    intro p
    rw [htpdef]
    exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hL0)) (mul_pos hsn0 (aa_pos n i p))
  -- the event is covered by the two exceptional events
  have hsub : {ξ : Coef n | ¬ ∀ p : Deg n,
      |energy ξ i p (A.output (field ξ i) w) -
          (p.1 : ℝ) * ∑ t : Fin q, Bcoef A i t (w, A.replies (field ξ i) w) *
            Tnode i (A.output (field ξ i) w) (A.queries (field ξ i) w t) ^ (p.1 - 1)| ≤
        4 * (Real.sqrt m * q + Real.sqrt L) / (sn * aMin n i)} ⊆
      {ξ : Coef n | Mb < (fin A w i ξ).1.2.1} ∪ {ξ : Coef n | ∃ p : Deg n,
        tp p ≤ |⟪ξ - (fin A w i ξ).2.1, feat i p (A.out (w, (fin A w i ξ).1.1))⟫|} := by
    intro ξ hbad
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨h1, h2⟩ := hnot
    have hs2 : (fin A w i ξ).1.2.1 ≤ Mb := not_lt.1 h1
    apply hbad
    intro p
    have hrep : (fin A w i ξ).1.1 = A.replies (field ξ i) w :=
      run_replies A w i (fun _ _ _ _ _ => ()) ξ 0 ()
    have hip : |⟪ξ - (fin A w i ξ).2.1, feat i p (A.output (field ξ i) w)⟫| ≤
        2 * Real.sqrt L * (sn * aa n i p) := by
      have h3 : ¬ tp p ≤ |⟪ξ - (fin A w i ξ).2.1,
          feat i p (A.out (w, (fin A w i ξ).1.1))⟫| := fun hle => h2 ⟨p, hle⟩
      rw [hrep, htpdef] at h3
      exact (not_le.1 h3).le
    have hE := energy_error A i hn ξ w p (s := fin A w i ξ) rfl
    have hr : Real.sqrt (fin A w i ξ).1.2.1 ≤ 4 * (Real.sqrt m * q) + 2 * Real.sqrt L := by
      refine (Real.sqrt_le_sqrt hs2).trans ?_
      rw [hMb]
      exact sqrt_M_le q (by linarith) hL0.le
    have hnf : ‖feat i p (A.output (field ξ i) w)‖ ≤ sn * aa n i p := by
      refine (norm_feat_le i p _).trans ?_
      rw [abs_of_pos (aa_pos n i p), abs_of_nonneg (Ccut_nonneg i _), hsn]
      exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (aa_pos n i p).le)
        (Ccut_le_one i _)
    exact final_bound hE hr hnf hip hsn2 hsn0 (aa_pos n i p) hamin0 (hamin p)
      (Real.sqrt_nonneg m) (Real.sqrt_nonneg L) (norm_nonneg _)
  -- the seen energy
  have hD : ((seenCount (allSteps i q) : ℕ) : ℝ) ≤ 3 * m * (q : ℝ) ^ 2 := by
    have h1 : ((seenCount (allSteps i q) : ℕ) : ℝ) ≤ (q : ℝ) * (1 + m * (2 * q)) := by
      rw [hm]
      exact_mod_cast seenCount_allSteps_le i q
    have h2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have h3 : (q : ℝ) ^ 2 ≤ m * (q : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hm1
    have e : (q : ℝ) * (1 + m * (2 * q)) = q + 2 * (m * (q : ℝ) ^ 2) := by ring
    rw [e] at h1
    linarith
  have hseen : stdGaussian (Coef n) {ξ : Coef n | Mb < (fin A w i ξ).1.2.1} ≤
      ENNReal.ofReal (ζ / 2) := by
    refine (meas_seen_le A w i Mb).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hMb]
    exact seen_const_le hP1 hζ0 hD hLe
  -- the unobserved part
  have hunobs : stdGaussian (Coef n) {ξ : Coef n | ∃ p : Deg n,
      tp p ≤ |⟪ξ - (fin A w i ξ).2.1, feat i p (A.out (w, (fin A w i ξ).1.1))⟫|} ≤
      ENNReal.ofReal (ζ / 2) := by
    refine (meas_unobs_le A w i tp htp).trans (ENNReal.ofReal_le_ofReal ?_)
    have hterm : ∀ p : Deg n,
        2 * Real.exp (-(tp p) ^ 2 / (2 * (Real.sqrt n * aa n i p) ^ 2)) =
          2 * Real.exp (-(2 * L)) := by
      intro p
      have hB : sn * aa n i p ≠ 0 := (mul_pos hsn0 (aa_pos n i p)).ne'
      have e : -(tp p) ^ 2 / (2 * (Real.sqrt n * aa n i p) ^ 2) = -(2 * L) := by
        rw [htpdef, ← hsn, div_eq_iff (by positivity)]
        have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
        calc -(2 * Real.sqrt L * (sn * aa n i p)) ^ 2
            = -(4 * Real.sqrt L ^ 2 * (sn * aa n i p) ^ 2) := by ring
          _ = -(2 * L) * (2 * (sn * aa n i p) ^ 2) := by rw [hsq]; ring
      rw [e]
    rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    exact unobs_const_le hP1 (by exact_mod_cast card_deg_le n) hζ0 hζ hLe
  calc stdGaussian (Coef n) _
      ≤ stdGaussian (Coef n) ({ξ : Coef n | Mb < (fin A w i ξ).1.2.1} ∪ {ξ : Coef n |
          ∃ p : Deg n, tp p ≤ |⟪ξ - (fin A w i ξ).2.1,
            feat i p (A.out (w, (fin A w i ξ).1.1))⟫|}) := measure_mono hsub
    _ ≤ ENNReal.ofReal (ζ / 2) + ENNReal.ofReal (ζ / 2) :=
        (measure_union_le _ _).trans (add_le_add hseen hunobs)
    _ = ENNReal.ofReal ζ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end SampQueryLB.Dev.Energy

end

-- ==================== P2M.SampQueryLB.Theorem6 ====================

section

/-!
# Theorem 6: the energy of an output after first-order queries of a field

Zhou, Suzuki, arXiv:2611.05813, Theorem 6 (p. 34).

* `theorem_6_a`: for every `n ≥ 1`, level `i`, number of queries `q ≥ 1` and field algorithm `A`
  there are measurable coefficients `B_t` of the seed and the replies such that, with probability
  at least `1 − ζ`, for every degree `p`

  `|energy_p(X) − p Σ_t B_t T_t^{p−1}| ≤ 4 (√(h − i + 1) q + √log(2P/ζ)) / (√n min_p a_{i,p})`.

  The bound for a fixed seed is `Energy.prob_fixed_seed`; the seed is integrated out by Tonelli's
  theorem, the event being measurable (`Energy.measurableSet_bad`).
* `theorem_6_main`: the statement, with the asymptotic part `theorem_6_b`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal NNReal ContDiff Topology

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC OAI.LogConcaveSampling SampQueryLB.Dev.Energy

/-- **Theorem 6, the probability bound.** -/
theorem theorem_6_a {n : ℕ} (hn : 1 ≤ n) (i : Lvl n) {q : ℕ} (hq : 1 ≤ q) (O : Type)
    [MeasurableSpace O] (μO : Measure O) [IsProbabilityMeasure μO] (A : FieldAlg n O q) :
    ∃ B : Fin q → O × Replies n q → ℝ, (∀ t, Measurable (B t)) ∧
      ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 2 →
        ((mu n).prod μO)
          {z | ¬ ∀ p : Deg n,
            |energy z.1 i p (A.output (field z.1 i) z.2) -
                (p.1 : ℝ) * ∑ t : Fin q, B t (z.2, A.replies (field z.1 i) z.2) *
                  Tnode i (A.output (field z.1 i) z.2) (A.queries (field z.1 i) z.2 t) ^
                    (p.1 - 1)| ≤
              4 * (Real.sqrt ((hh n - i + 1 : ℕ) : ℝ) * q +
                Real.sqrt (Real.log (2 * PP n / ζ))) /
                (Real.sqrt n * aMin n i)} ≤ ENNReal.ofReal ζ := by
  refine ⟨Bcoef A i, fun t => measurable_Bcoef A i t, fun ζ hζ0 hζ => ?_⟩
  have hS := measurableSet_bad A i
    (4 * (Real.sqrt ((hh n - i + 1 : ℕ) : ℝ) * q + Real.sqrt (Real.log (2 * PP n / ζ))) /
      (Real.sqrt n * aMin n i))
  have : IsProbabilityMeasure (mu n) := by
    unfold mu
    infer_instance
  rw [Measure.prod_apply_symm hS]
  refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal ζ) fun w => ?_) ?_
  · exact prob_fixed_seed hn hq A i w hζ0 hζ
  · rw [lintegral_const, measure_univ, mul_one]

/-- **Theorem 6.** -/
theorem theorem_6_main :
    ∃ C : ℝ, 0 < C ∧
      (∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ (i : Lvl n) (q : ℕ), 1 ≤ q →
        ∀ (O : Type) [MeasurableSpace O] [StandardBorelSpace O] (μO : Measure O)
          [IsProbabilityMeasure μO] (A : FieldAlg n O q),
          ∃ B : Fin q → O × Replies n q → ℝ, (∀ t, Measurable (B t)) ∧
            ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 2 →
              ((mu n).prod μO)
                {z | ¬ ∀ p : Deg n,
                  |energy z.1 i p (A.output (field z.1 i) z.2) -
                      (p.1 : ℝ) * ∑ t : Fin q, B t (z.2, A.replies (field z.1 i) z.2) *
                        Tnode i (A.output (field z.1 i) z.2) (A.queries (field z.1 i) z.2 t) ^
                          (p.1 - 1)| ≤
                    C * (Real.sqrt ((hh n - i + 1 : ℕ) : ℝ) * q +
                      Real.sqrt (Real.log (2 * PP n / ζ))) /
                      (Real.sqrt n * aMin n i)} ≤ ENNReal.ofReal ζ) ∧
      ForChosenConstants fun c =>
        ∀ ζ : ℕ → ℝ, (∀ n, 0 < ζ n ∧ ζ n < 1 / 2) →
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Real.log (1 / ζ n) ≤ (n : ℝ) ^ ε) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (i : Lvl n) (q : ℕ), 1 ≤ q → q < QQ n →
            C * (Real.sqrt ((hh n - i + 1 : ℕ) : ℝ) * q +
                Real.sqrt (Real.log (2 * PP n / ζ n))) / (Real.sqrt n * aMin n i) ≤
              ε * beta c n i :=
  ⟨4, by norm_num, ⟨1, fun _ hn i _ hq O _ _ μO _ A => theorem_6_a hn i hq O μO A⟩,
    theorem_6_b 4 (by norm_num)⟩

end SampQueryLB.Dev

end

-- ==================== the statement ====================

section

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology
open SampQueryLB.WarmSLC

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      (∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ (i : Lvl n) (q : ℕ), 1 ≤ q →
        ∀ (O : Type) [MeasurableSpace O] [StandardBorelSpace O] (μO : Measure O)
          [IsProbabilityMeasure μO] (A : FieldAlg n O q),
          ∃ B : Fin q → O × Replies n q → ℝ, (∀ t, Measurable (B t)) ∧
            ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 2 →
              ((mu n).prod μO)
                {z | ¬ ∀ p : Deg n,
                  |energy z.1 i p (A.output (field z.1 i) z.2) -
                      (p.1 : ℝ) * ∑ t : Fin q, B t (z.2, A.replies (field z.1 i) z.2) *
                        Tnode i (A.output (field z.1 i) z.2) (A.queries (field z.1 i) z.2 t) ^
                          (p.1 - 1)| ≤
                    C * (Real.sqrt ((hh n - i + 1 : ℕ) : ℝ) * q +
                      Real.sqrt (Real.log (2 * PP n / ζ))) /
                      (Real.sqrt n * aMin n i)} ≤ ENNReal.ofReal ζ) ∧
      ForChosenConstants fun c =>
        ∀ ζ : ℕ → ℝ, (∀ n, 0 < ζ n ∧ ζ n < 1 / 2) →
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Real.log (1 / ζ n) ≤ (n : ℝ) ^ ε) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (i : Lvl n) (q : ℕ), 1 ≤ q → q < QQ n →
            C * (Real.sqrt ((hh n - i + 1 : ℕ) : ℝ) * q +
                Real.sqrt (Real.log (2 * PP n / ζ n))) / (Real.sqrt n * aMin n i) ≤
              ε * beta c n i :=
  SampQueryLB.Dev.theorem_6_main

end
