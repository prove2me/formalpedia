-- Prove2me | solution 1 for SampQueryLB.WarmSLC.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-28T12:45:21.268654+00:00
-- url     : https://prove2.me/submissions/70c59f64-f692-4236-8d30-5b6cd0e38a53

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments

/-!
This file is assembled from the modules
  P2M.SampQueryLB.Tensor.Telescope
  P2M.SampQueryLB.Tensor.Slots
  P2M.SampQueryLB.Tensor.Levels
  P2M.SampQueryLB.Tensor.Cutoff
  P2M.SampQueryLB.Tensor.Feat
  P2M.SampQueryLB.Family.Smooth
  P2M.SampQueryLB.Params
  P2M.SampQueryLB.Beta
  P2M.SampQueryLB.Gate.Cuts
  P2M.SampQueryLB.Degs
  P2M.SampQueryLB.Gate.Smooth
  P2M.SampQueryLB.Gate.Prefix
  P2M.SampQueryLB.Gauss.OneDim
  P2M.SampQueryLB.Gauss.Tails
  P2M.SampQueryLB.Prop42.ExpType
  P2M.SampQueryLB.Prop42.Rotation
  P2M.SampQueryLB.Prop42.Net
  P2M.SampQueryLB.Prop42.SupNet
  P2M.SampQueryLB.Prop42.Admissible
  P2M.SampQueryLB.Prop42.Curve
  P2M.SampQueryLB.Prop42.Line
  P2M.SampQueryLB.Prop42.FieldLine
  P2M.SampQueryLB.Prop42.Arith
  P2M.SampQueryLB.Prop42.Consts
  P2M.SampQueryLB.Prop42.GateLine
  P2M.SampQueryLB.Prop42.Load
  P2M.SampQueryLB.Prop42.Hessian
  P2M.SampQueryLB.Prop42.Even
  P2M.SampQueryLB.Prop42.Minimizer
  P2M.SampQueryLB.Proposition42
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
    calc Real.log (2 * PP n) ≤ (QQ n : ℝ) ^ 65 := h1
      _ = (QQ n : ℝ) ^ 65 * 1 := (mul_one _).symm
      _ ≤ (QQ n : ℝ) ^ 65 * (QQ n : ℝ) ^ 65 := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = ((QQ n : ℝ) ^ 65) ^ 2 := (sq _).symm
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
    have h1 : c.eta * c.lam ≤ 1 := by
      have h3 := mul_le_mul hη1 hlam1 hlam.le zero_le_one
      linarith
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
      have h3 := one_le_mul_of_one_le_of_one_le hCg hQE
      linarith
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
  have h6 := mul_le_mul_of_nonneg_right hbig hθ0.le
  rw [h5] at h6
  linarith

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Gate.Cuts ====================

section

/-!
# The fixed cutoff functions of the gate (footnotes 2–5) and the sign of the parameters

Zhou, Suzuki, arXiv:2611.05813, §4.1, footnotes 2–5 (pp. 24–25): the radial cutoff `χ`, the odd
truncation `phi`, the gate's radial cutoff `J` and the energy-error cutoff `g` are all built from
`ϱ(t) = e^{-1/t}` through the ratio `G(a, b) = ϱ(a) / (ϱ(a) + ϱ(b))`. This file records where they
vanish, where they equal one, and that they are smooth. It also records `τ > 0` and `β_i > 0`.
-/

open scoped ContDiff

namespace SampQueryLB.Dev.Gate

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor

/-! ## The ratio `G(a, b)` -/

/-- `G(a, b) = ϱ(a) / (ϱ(a) + ϱ(b))`, the common form of the factors of `χ`, `J`, `g` and of the
integrand of `phi`. -/
noncomputable def G2 (a b : ℝ) : ℝ := bumpRho a / (bumpRho a + bumpRho b)

lemma G2_nonneg (a b : ℝ) : 0 ≤ G2 a b :=
  div_nonneg (bumpRho_nonneg a) (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg b))

lemma G2_le_one (a b : ℝ) : G2 a b ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (bumpRho_nonneg b))
    (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg b))

lemma G2_of_nonpos {a : ℝ} (h : a ≤ 0) (b : ℝ) : G2 a b = 0 := by
  unfold G2
  rw [bumpRho_of_nonpos h, zero_div]

lemma G2_eq_one {a b : ℝ} (ha : 0 < a) (hb : b ≤ 0) : G2 a b = 1 := by
  unfold G2
  rw [bumpRho_of_nonpos hb, add_zero, div_self (bumpRho_pos ha).ne']

lemma G2_den_pos {a b : ℝ} (h : 0 < a + b) : 0 < bumpRho a + bumpRho b := by
  by_cases ha : 0 < a
  · exact add_pos_of_pos_of_nonneg (bumpRho_pos ha) (bumpRho_nonneg b)
  · exact add_pos_of_nonneg_of_pos (bumpRho_nonneg a) (bumpRho_pos (by linarith [not_lt.1 ha]))

lemma contDiffAt_G2 {f g : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ ∞ f r) (hg : ContDiffAt ℝ ∞ g r)
    (h : 0 < f r + g r) : ContDiffAt ℝ ∞ (fun s => G2 (f s) (g s)) r := by
  have hf' : ContDiffAt ℝ ∞ (fun s => bumpRho (f s)) r := contDiff_bumpRho.contDiffAt.comp r hf
  have hg' : ContDiffAt ℝ ∞ (fun s => bumpRho (g s)) r := contDiff_bumpRho.contDiffAt.comp r hg
  exact hf'.div (hf'.add hg') (G2_den_pos h).ne'

lemma contDiff_G2 {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ r, 0 < f r + g r) : ContDiff ℝ ∞ fun s => G2 (f s) (g s) :=
  contDiff_iff_contDiffAt.2 fun r => contDiffAt_G2 hf.contDiffAt hg.contDiffAt (h r)

/-! ## The gate's radial cutoff `J` and the cutoff `χ` -/

lemma Jcut_eq (r : ℝ) : Jcut r = G2 (r - 0.725) (0.75 - r) * G2 (0.925 - r) (r - 0.9) := rfl

lemma Jcut_nonneg (r : ℝ) : 0 ≤ Jcut r := by
  rw [Jcut_eq]
  exact mul_nonneg (G2_nonneg _ _) (G2_nonneg _ _)

lemma Jcut_le_one (r : ℝ) : Jcut r ≤ 1 := by
  rw [Jcut_eq]
  exact mul_le_one₀ (G2_le_one _ _) (G2_nonneg _ _) (G2_le_one _ _)

lemma Jcut_of_le {r : ℝ} (h : r ≤ 0.725) : Jcut r = 0 := by
  rw [Jcut_eq, G2_of_nonpos (by linarith), zero_mul]

/-- `J` is supported in `(0.725, 0.925)`. -/
lemma Jcut_ne_zero_imp {r : ℝ} (h : Jcut r ≠ 0) : 0.725 < r ∧ r < 0.925 := by
  rw [Jcut_eq] at h
  constructor
  · by_contra hc
    exact h (by rw [G2_of_nonpos (by linarith [not_lt.1 hc]), zero_mul])
  · by_contra hc
    exact h (by rw [G2_of_nonpos (a := 0.925 - r) (by linarith [not_lt.1 hc]), mul_zero])

lemma contDiff_Jcut : ContDiff ℝ ∞ Jcut := by
  have h : Jcut = fun r => G2 (r - 0.725) (0.75 - r) * G2 (0.925 - r) (r - 0.9) := rfl
  rw [h]
  exact (contDiff_G2 (f := fun r : ℝ => r - 0.725) (g := fun r : ℝ => 0.75 - r)
      (contDiff_id.sub contDiff_const) (contDiff_const.sub contDiff_id)
      (fun r => by show (0 : ℝ) < r - 0.725 + (0.75 - r); linarith)).mul
    (contDiff_G2 (f := fun r : ℝ => 0.925 - r) (g := fun r : ℝ => r - 0.9)
      (contDiff_const.sub contDiff_id) (contDiff_id.sub contDiff_const)
      (fun r => by show (0 : ℝ) < 0.925 - r + (r - 0.9); linarith))

/-- `χ = 1` on `[0.7, 0.95]`. -/
lemma chiCut_eq_one {r : ℝ} (h1 : 0.7 ≤ r) (h2 : r ≤ 0.95) : chiCut r = 1 := by
  unfold chiCut
  rw [bumpRho_of_nonpos (by linarith : (0.7 : ℝ) - r ≤ 0),
    bumpRho_of_nonpos (by linarith : r - (0.95 : ℝ) ≤ 0), add_zero, add_zero,
    div_self (bumpRho_pos (by linarith : (0 : ℝ) < r - 0.65)).ne',
    div_self (bumpRho_pos (by linarith : (0 : ℝ) < 1 - r)).ne', mul_one]

/-! ## The energy-error cutoff `g` -/

lemma gCut_eq (t : ℝ) : gCut t = G2 (1 - t) (t - 1 / 2) := rfl

lemma gCut_nonneg (t : ℝ) : 0 ≤ gCut t := G2_nonneg _ _

lemma gCut_le_one (t : ℝ) : gCut t ≤ 1 := G2_le_one _ _

/-- `g` vanishes on `[1, ∞)`. -/
lemma lt_one_of_gCut_ne_zero {t : ℝ} (h : gCut t ≠ 0) : t < 1 := by
  by_contra hc
  exact h (G2_of_nonpos (by linarith [not_lt.1 hc]) _)

/-- `g = 1` on `(-∞, 1/2]`. -/
lemma gCut_eq_one {t : ℝ} (h : t ≤ 1 / 2) : gCut t = 1 :=
  G2_eq_one (by linarith) (by linarith)

lemma contDiff_gCut : ContDiff ℝ ∞ gCut := by
  have h : gCut = fun t => G2 (1 - t) (t - 1 / 2) := rfl
  rw [h]
  exact contDiff_G2 (f := fun t : ℝ => 1 - t) (g := fun t : ℝ => t - 1 / 2)
    (contDiff_const.sub contDiff_id) (contDiff_id.sub contDiff_const)
    (fun t => by show (0 : ℝ) < 1 - t + (t - 1 / 2); linarith)

/-! ## The truncation `phi` and the energy truncation `U_i` -/

/-- The integrand of `phi`. -/
noncomputable def phiD (s : ℝ) : ℝ := G2 (2 - |s|) (|s| - 1)

lemma contDiff_phiD : ContDiff ℝ ∞ phiD := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : |s| < 1
  · have hev : phiD =ᶠ[nhds s] fun _ => 1 := by
      have hopen : IsOpen {u : ℝ | |u| < 1} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hs] with u hu
      have hu' : |u| < 1 := hu
      exact G2_eq_one (by linarith) (by linarith)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hs0 : s ≠ 0 := by
      rintro rfl
      exact hs (by simp)
    have habs : ContDiffAt ℝ ∞ (fun u : ℝ => |u|) s := contDiffAt_abs hs0
    exact contDiffAt_G2 (f := fun u : ℝ => 2 - |u|) (g := fun u : ℝ => |u| - 1)
      (contDiffAt_const.sub habs) (habs.sub contDiffAt_const)
      (by show (0 : ℝ) < 2 - |s| + (|s| - 1); linarith)

lemma hasDerivAt_phiTrunc (t : ℝ) : HasDerivAt phiTrunc (phiD t) t := by
  have hc : Continuous phiD := contDiff_phiD.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- `phi` is smooth. -/
lemma contDiff_phiTrunc : ContDiff ℝ ∞ phiTrunc := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hasDerivAt_phiTrunc t).differentiableAt, ?_⟩
  have hd : deriv phiTrunc = phiD := funext fun t => (hasDerivAt_phiTrunc t).deriv
  rw [hd]
  exact contDiff_phiD

/-- `U_i` is smooth. -/
lemma contDiff_Ucut (c : Consts) (n i : ℕ) : ContDiff ℝ ∞ (Ucut c n i) := by
  have h : Ucut c n i = fun s : ℝ => (n : ℝ) * beta c n i ^ 2 / lamN c n *
      phiTrunc (lamN c n * s / ((n : ℝ) * beta c n i)) := rfl
  rw [h]
  exact contDiff_const.mul (contDiff_phiTrunc.comp ((contDiff_const.mul contDiff_id).div_const _))

/-! ## The sign of the parameters -/

lemma one_le_PP (n : ℕ) : (1 : ℝ) ≤ (PP n : ℝ) := by
  have h : 1 ≤ QQ n ^ 64 := Nat.one_le_pow _ _ (QQ_pos n)
  exact_mod_cast h

lemma tau_pos (n : ℕ) : 0 < tau n := by
  unfold tau
  have h : 0 < Real.log (2 * PP n) := Real.log_pos (by linarith [one_le_PP n])
  positivity

/-- `β_i > 0`. -/
lemma beta_pos (c : Consts) (hCg : 1 ≤ c.Cg) (hη : 0 < c.eta) (hlam : 0 < c.lam) (n i : ℕ) :
    0 < beta c n i := by
  have hθ0 : 0 < c.eta * lamN c n := mul_pos hη (div_pos hlam (by positivity))
  have hD : ∀ j, 0 < DD c n j := fun j => (DD_le c hCg n j).1
  have hρ : ∀ j, 1 + DD c n j / (c.eta * lamN c n) ≤
      1 + c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) / (c.eta * lamN c n) := fun j => by
    have h1 := div_le_div_of_nonneg_right (DD_le c hCg n j).2 hθ0.le
    linarith
  have hρ0 : 0 < 1 + c.Cg * (QQ n : ℝ) ^ (458 + 296 * (hh n + 1)) / (c.eta * lamN c n) := by
    have h1 := hρ 0
    have h2 := div_pos (hD 0) hθ0
    linarith
  exact lt_of_lt_of_le (div_pos hθ0 (pow_pos hρ0 i)) (beta_ge c n rfl hθ0 hD hρ i)

end SampQueryLB.Dev.Gate

end

-- ==================== P2M.SampQueryLB.Degs ====================

section

/-!
# The degree set and the amplitudes `a_{i,p}`

Zhou, Suzuki, arXiv:2611.05813, (14) and (61) (pp. 24, 56): the degree set `{4, 6, …, P}` is
nonempty, its elements lie in `[4, P]`, and `a_{i,p} ≥ Q^{-(322 + 222(h+1))}`.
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

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Gate.Smooth ====================

section

/-!
# Smoothness of the gates and of the prefix potentials (Lemma 4.1)

Zhou, Suzuki, arXiv:2611.05813, §4.1, Lemma 4.1 (p. 25): the gates `G_i`, the gate products `A_i`
and the potentials `V_i` are smooth. Here they are shown to be smooth jointly in the coefficient
vector and the point, which gives at once the smoothness in the point for fixed coefficients and
the Borel measurability of the gradient as a function of both.

The radial factors `J(‖x_j‖/√n)` are smooth because `J` vanishes near `0`; the logarithm in the
gate is applied to a sum of hyperbolic cosines, which is positive.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Gate

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## Radial functions of one block -/

/-- A function vanishing on `(-∞, r₀]`, `r₀ > 0`, composed with `x ↦ ‖x_l‖/√n` vanishes near a
point whose block `l` is zero. -/
lemma eventually_radial_eq_zero {f : ℝ → ℝ} {r0 : ℝ} (hr0 : 0 < r0)
    (h0 : ∀ r, r ≤ r0 → f r = 0) {x : Point (dn n)} {l : Lvl n} (h : blk x l = 0) :
    ∀ᶠ x' in nhds x, f (‖blk x' l‖ / Real.sqrt n) = 0 := by
  by_cases hn : n = 0
  · subst hn
    refine Filter.Eventually.of_forall fun x' => ?_
    rw [Nat.cast_zero, Real.sqrt_zero, div_zero]
    exact h0 0 hr0.le
  · have hnpos : (0 : ℝ) < Real.sqrt n :=
      Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hmem : Metric.ball x (r0 * Real.sqrt n) ∈ nhds x :=
      Metric.ball_mem_nhds x (by positivity)
    filter_upwards [hmem] with x' hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have h1 := norm_blk_sub_le x x' l
    rw [h, sub_zero] at h1
    refine h0 _ ?_
    rw [div_le_iff₀ hnpos]
    linarith

lemma contDiff_radial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r0 : ℝ} (hr0 : 0 < r0)
    (h0 : ∀ r, r ≤ r0 → f r = 0) (l : Lvl n) :
    ContDiff ℝ ∞ fun x : Point (dn n) => f (‖blk x l‖ / Real.sqrt n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : blk x l = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_radial_eq_zero hr0 h0 h)
  · exact hf.contDiffAt.comp x ((((contDiff_blk l).contDiffAt).norm ℝ h).div_const _)

/-! ## Fields and energies, jointly in `(Ξ, x)` -/

lemma contDiff_fieldp_joint (j : Lvl n) (p : Deg n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => fieldp z.1 j p z.2 := by
  have h : (fun z : Coef n × Point (dn n) => fieldp z.1 j p z.2) =
      fun z => ⟪z.1, feat j p z.2⟫ := rfl
  rw [h]
  exact contDiff_fst.inner ℝ ((contDiff_feat j p).comp contDiff_snd)

lemma contDiff_field_joint (j : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => field z.1 j z.2 := by
  have h : (fun z : Coef n × Point (dn n) => field z.1 j z.2) =
      fun z => ⟪z.1, featLevel j z.2⟫ := rfl
  rw [h]
  exact contDiff_fst.inner ℝ ((contDiff_featLevel j).comp contDiff_snd)

lemma contDiff_energy_joint (j : Lvl n) (p : Deg n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => energy z.1 j p z.2 := by
  have h : (fun z : Coef n × Point (dn n) => energy z.1 j p z.2) =
      fun z => fieldp z.1 j p z.2 / ((n : ℝ) * aa n j p ^ 2) := rfl
  rw [h]
  exact (contDiff_fieldp_joint j p).div_const _

/-! ## The gate -/

/-- The sum inside the logarithm of the gate (19). -/
noncomputable def coshSum (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) : ℝ :=
  ∑ p : Deg n, 2 * Real.cosh (tau n / (epsG * beta c n i) * (energy Ξ i p x + beta c n i))

lemma coshSum_pos (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    0 < coshSum c Ξ i x := by
  have hne : Nonempty (Deg n) := ⟨⟨4, four_mem_degs n⟩⟩
  exact Finset.sum_pos (fun p _ => mul_pos two_pos (Real.cosh_pos _)) Finset.univ_nonempty

lemma gate_eq (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    gate c Ξ i x =
      (∏ j ∈ Finset.univ.filter (fun j : Lvl n => i ≤ j), Jcut (‖blk x j‖ / Real.sqrt n)) *
        gCut ((1 / tau n) * Real.log (coshSum c Ξ i x)) := rfl

lemma gate_nonneg (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    0 ≤ gate c Ξ i x := by
  rw [gate_eq]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Jcut_nonneg _) (gCut_nonneg _)

lemma gateProd_nonneg (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    0 ≤ gateProd c Ξ i x :=
  Finset.prod_nonneg fun _ _ => gate_nonneg c Ξ _ x

lemma contDiff_coshSum_joint (c : Consts) (i : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => coshSum c z.1 i z.2 := by
  have h : (fun z : Coef n × Point (dn n) => coshSum c z.1 i z.2) = fun z =>
      ∑ p : Deg n, 2 * Real.cosh (tau n / (epsG * beta c n i) *
        (energy z.1 i p z.2 + beta c n i)) := rfl
  rw [h]
  exact ContDiff.sum fun p _ => contDiff_const.mul
    ((contDiff_const.mul ((contDiff_energy_joint i p).add contDiff_const)).cosh)

/-- The gate is smooth, jointly in the coefficients and the point. -/
theorem contDiff_gate_joint (c : Consts) (i : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => gate c z.1 i z.2 := by
  have h : (fun z : Coef n × Point (dn n) => gate c z.1 i z.2) = fun z =>
      (∏ j ∈ Finset.univ.filter (fun j : Lvl n => i ≤ j), Jcut (‖blk z.2 j‖ / Real.sqrt n)) *
        gCut ((1 / tau n) * Real.log (coshSum c z.1 i z.2)) := rfl
  rw [h]
  have hJ : ∀ j : Lvl n, ContDiff ℝ ∞ fun z : Coef n × Point (dn n) =>
      Jcut (‖blk z.2 j‖ / Real.sqrt n) := fun j =>
    (contDiff_radial contDiff_Jcut (r0 := 0.725) (by norm_num)
      (fun r hr => Jcut_of_le hr) j).comp contDiff_snd
  have hlog : ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => Real.log (coshSum c z.1 i z.2) :=
    (contDiff_coshSum_joint c i).log fun z => (coshSum_pos c z.1 i z.2).ne'
  exact (contDiff_prod fun j _ => hJ j).mul (contDiff_gCut.comp (contDiff_const.mul hlog))

/-- The gate product is smooth, jointly in the coefficients and the point. -/
theorem contDiff_gateProd_joint (c : Consts) (i : Lvl n) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => gateProd c z.1 i z.2 := by
  have h : (fun z : Coef n × Point (dn n) => gateProd c z.1 i z.2) = fun z =>
      ∏ j ∈ Finset.univ.filter (fun j : Lvl n => j < i), gate c z.1 j z.2 := rfl
  rw [h]
  exact contDiff_prod fun j _ => contDiff_gate_joint c j

/-- The prefix potentials are smooth, jointly in the coefficients and the point. -/
theorem contDiff_Vpre_joint (c : Consts) (k : ℕ) :
    ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => Vpre c z.1 k z.2 := by
  have h : (fun z : Coef n × Point (dn n) => Vpre c z.1 k z.2) = fun z =>
      3 / 4 * ‖z.2‖ ^ 2 + ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < k),
        gateProd c z.1 j z.2 * Ucut c n j (field z.1 j z.2) := rfl
  rw [h]
  have hB : ContDiff ℝ ∞ fun z : Coef n × Point (dn n) => ‖z.2‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  exact (contDiff_const.mul hB).add (ContDiff.sum fun j _ =>
    (contDiff_gateProd_joint c j).mul ((contDiff_Ucut c n j).comp (contDiff_field_joint j)))

/-! ## Smoothness in the point -/

theorem contDiff_gate (c : Consts) (Ξ : Coef n) (i : Lvl n) : ContDiff ℝ ∞ (gate c Ξ i) := by
  have h := (contDiff_gate_joint c i).comp (contDiff_prodMk_right Ξ)
  exact h

theorem contDiff_gateProd (c : Consts) (Ξ : Coef n) (i : Lvl n) :
    ContDiff ℝ ∞ (gateProd c Ξ i) := by
  have h := (contDiff_gateProd_joint c i).comp (contDiff_prodMk_right Ξ)
  exact h

/-- **Lemma 4.1.** The prefix potentials are smooth. -/
theorem contDiff_Vpre (c : Consts) (Ξ : Coef n) (k : ℕ) : ContDiff ℝ ∞ (Vpre c Ξ k) := by
  have h := (contDiff_Vpre_joint c k).comp (contDiff_prodMk_right Ξ)
  exact h

lemma differentiable_gateProd (c : Consts) (Ξ : Coef n) (i : Lvl n) :
    Differentiable ℝ (gateProd c Ξ i) :=
  (contDiff_gateProd c Ξ i).differentiable (by simp)

lemma differentiable_Vpre (c : Consts) (Ξ : Coef n) (k : ℕ) : Differentiable ℝ (Vpre c Ξ k) :=
  (contDiff_Vpre c Ξ k).differentiable (by simp)

/-! ## Measurability of the gradients -/

/-- The gradient in the point of a jointly continuous function is a Borel function of the
parameter and the point. -/
lemma measurable_gradient_param {f : Coef n → Point (dn n) → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Measurable fun z : Coef n × Point (dn n) => gradient (f z.1) z.2 := by
  have h1 : Measurable fun z : Coef n × Point (dn n) => fderiv ℝ (f z.1) z.2 :=
    measurable_fderiv_with_param ℝ hf
  have h2 : Measurable fun L : Point (dn n) →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ (Point (dn n))).symm L :=
    (InnerProductSpace.toDual ℝ (Point (dn n))).symm.continuous.measurable
  have h3 := h2.comp h1
  exact h3

lemma measurable_gradient_Vpre (c : Consts) (k : ℕ) :
    Measurable fun z : Coef n × Point (dn n) => gradient (Vpre c z.1 k) z.2 :=
  measurable_gradient_param (f := fun Ξ => Vpre c Ξ k) (contDiff_Vpre_joint c k).continuous

lemma measurable_gradient_gateProd (c : Consts) (i : Lvl n) :
    Measurable fun z : Coef n × Point (dn n) => gradient (gateProd c z.1 i) z.2 :=
  measurable_gradient_param (f := fun Ξ => gateProd c Ξ i) (contDiff_gateProd_joint c i).continuous

end SampQueryLB.Dev.Gate

end

-- ==================== P2M.SampQueryLB.Gate.Prefix ====================

section

/-!
# The step from `V_{i-1}` to `V_i`, and the dependence on the coefficients of lower levels

Zhou, Suzuki, arXiv:2611.05813, §4.1 and Lemma 4.5 (p. 32): `V_i = V_{i-1} + A_i U_i(H_i)`, hence
`grad V_i = grad V_{i-1} + U_i(H_i) grad A_i + A_i U_i'(H_i) grad H_i`; the gate product `A_i` is
nonnegative, so its gradient vanishes at its zeros; and `A_i`, `V_{i-1}` depend on the coefficient
vector only through its blocks of levels `< i`.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Gate

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## Dependence on the coefficients -/

lemma fieldp_congr {Ξ Ξ' : Coef n} {j : Lvl n} (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k)
    (p : Deg n) (x : Point (dn n)) : fieldp Ξ j p x = fieldp Ξ' j p x := by
  unfold fieldp
  rw [inner_eq_sum, inner_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.1 = (j, p)
  · rw [h k (by rw [hk])]
  · have h0 : feat j p x k = 0 := by
      show (if k.1 = (j, p) then _ else _) = _
      rw [if_neg hk]
    rw [h0, mul_zero, mul_zero]

lemma field_eq_sum (Ξ : Coef n) (j : Lvl n) (x : Point (dn n)) :
    field Ξ j x = ∑ p : Deg n, fieldp Ξ j p x := by
  unfold field fieldp featLevel
  rw [inner_sum]

lemma field_congr {Ξ Ξ' : Coef n} {j : Lvl n} (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k)
    (x : Point (dn n)) : field Ξ j x = field Ξ' j x := by
  rw [field_eq_sum, field_eq_sum]
  exact Finset.sum_congr rfl fun p _ => fieldp_congr h p x

lemma energy_congr {Ξ Ξ' : Coef n} {j : Lvl n} (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k)
    (p : Deg n) (x : Point (dn n)) : energy Ξ j p x = energy Ξ' j p x := by
  unfold energy
  rw [fieldp_congr h p x]

/-- The gate of level `j` depends only on the coefficients of level `j`. -/
lemma gate_congr (c : Consts) {Ξ Ξ' : Coef n} {j : Lvl n}
    (h : ∀ k : CIdx n, k.1.1 = j → Ξ k = Ξ' k) : gate c Ξ j = gate c Ξ' j := by
  funext x
  rw [gate_eq, gate_eq]
  have e : coshSum c Ξ j x = coshSum c Ξ' j x := by
    unfold coshSum
    exact Finset.sum_congr rfl fun p _ => by rw [energy_congr h p x]
  rw [e]

/-- `A_i` depends only on the coefficients of levels `< i`. -/
lemma gateProd_congr (c : Consts) {Ξ Ξ' : Coef n} {i : Lvl n}
    (h : ∀ k : CIdx n, k.1.1 < i → Ξ k = Ξ' k) : gateProd c Ξ i = gateProd c Ξ' i := by
  funext x
  unfold gateProd
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j < i := (Finset.mem_filter.1 hj).2
  rw [gate_congr c (fun k hk => h k (by rw [hk]; exact hji))]

/-- `Vpre c Ξ m` depends only on the coefficients of levels `< m`. -/
lemma Vpre_congr (c : Consts) {Ξ Ξ' : Coef n} {m : ℕ}
    (h : ∀ k : CIdx n, (k.1.1 : ℕ) < m → Ξ k = Ξ' k) : Vpre c Ξ m = Vpre c Ξ' m := by
  funext x
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < m),
        gateProd c Ξ j x * Ucut c n j (field Ξ j x) =
      ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < m),
        gateProd c Ξ' j x * Ucut c n j (field Ξ' j x) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : (j : ℕ) < m := (Finset.mem_filter.1 hj).2
    have hA : gateProd c Ξ j = gateProd c Ξ' j :=
      gateProd_congr (i := j) c fun k hk => h k (lt_trans (Fin.lt_def.1 hk) hjm)
    have hF : field Ξ j x = field Ξ' j x :=
      field_congr (j := j) (fun k hk => h k (by rw [hk]; exact hjm)) x
    rw [hA, hF]
  show Bq x + _ = Bq x + _
  rw [hsum]

/-! ## One step of the potential -/

/-- `V_i = V_{i-1} + A_i U_i(H_i)`. -/
lemma Vpre_succ (c : Consts) (Ξ : Coef n) (i : Lvl n) :
    Vpre c Ξ (i + 1) =
      fun x => Vpre c Ξ i x + gateProd c Ξ i x * Ucut c n i (field Ξ i x) := by
  funext x
  unfold Vpre
  have hs : Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ) + 1) =
      insert i (Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
      · exact Or.inr h1
      · exact Or.inl (Fin.ext h1)
    · rintro (h1 | h1)
      · rw [h1]
        exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt h1
  have hni : i ∉ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ)) := by
    rw [Finset.mem_filter]
    exact fun h => lt_irrefl _ h.2
  rw [hs, Finset.sum_insert hni]
  ring

lemma inner_gradient {d : ℕ} (f : Point d → ℝ) (x v : Point d) :
    ⟪gradient f x, v⟫ = fderiv ℝ f x v := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

lemma differentiable_Ucut (c : Consts) (n i : ℕ) : Differentiable ℝ (Ucut c n i) :=
  (contDiff_Ucut c n i).differentiable (by simp)

/-- `grad V_i = grad V_{i-1} + U_i(H_i) grad A_i + A_i U_i'(H_i) grad H_i`, at every point. -/
theorem gradient_Vpre_succ (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    gradient (Vpre c Ξ (i + 1)) x = gradient (Vpre c Ξ i) x +
      (Ucut c n i (field Ξ i x) • gradient (gateProd c Ξ i) x +
        (gateProd c Ξ i x * deriv (Ucut c n i) (field Ξ i x)) • gradient (field Ξ i) x) := by
  have hV : HasFDerivAt (Vpre c Ξ i) (fderiv ℝ (Vpre c Ξ i) x) x :=
    (differentiable_Vpre c Ξ i x).hasFDerivAt
  have hA : HasFDerivAt (gateProd c Ξ i) (fderiv ℝ (gateProd c Ξ i) x) x :=
    (differentiable_gateProd c Ξ i x).hasFDerivAt
  have hH : HasFDerivAt (field Ξ i) (fderiv ℝ (field Ξ i) x) x :=
    (differentiable_field Ξ i x).hasFDerivAt
  have hU : HasDerivAt (Ucut c n i) (deriv (Ucut c n i) (field Ξ i x)) (field Ξ i x) :=
    (differentiable_Ucut c n i _).hasDerivAt
  have hUH : HasFDerivAt (fun y => Ucut c n i (field Ξ i y))
      (deriv (Ucut c n i) (field Ξ i x) • fderiv ℝ (field Ξ i) x) x :=
    hU.comp_hasFDerivAt x hH
  have hsum := hV.add (hA.mul hUH)
  have e : fderiv ℝ (Vpre c Ξ (i + 1)) x = fderiv ℝ (Vpre c Ξ i) x +
      (gateProd c Ξ i x • (deriv (Ucut c n i) (field Ξ i x) • fderiv ℝ (field Ξ i) x) +
        Ucut c n i (field Ξ i x) • fderiv ℝ (gateProd c Ξ i) x) := by
    rw [Vpre_succ]
    exact hsum.fderiv
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient, inner_gradient, inner_gradient, e]
  show fderiv ℝ (Vpre c Ξ i) x v +
    (gateProd c Ξ i x * (deriv (Ucut c n i) (field Ξ i x) * fderiv ℝ (field Ξ i) x v) +
      Ucut c n i (field Ξ i x) * fderiv ℝ (gateProd c Ξ i) x v) = _
  ring

/-- The gradient of the gate product vanishes at its zeros (it is nonnegative). -/
theorem gradient_gateProd_eq_zero (c : Consts) (Ξ : Coef n) (i : Lvl n) {x : Point (dn n)}
    (h : gateProd c Ξ i x = 0) : gradient (gateProd c Ξ i) x = 0 := by
  have hmin : IsLocalMin (gateProd c Ξ i) x := by
    show ∀ᶠ y in nhds x, gateProd c Ξ i x ≤ gateProd c Ξ i y
    refine Filter.Eventually.of_forall fun y => ?_
    rw [h]
    exact gateProd_nonneg c Ξ i y
  unfold gradient
  rw [hmin.fderiv_eq_zero, map_zero]

end SampQueryLB.Dev.Gate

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

-- ==================== P2M.SampQueryLB.Prop42.ExpType ====================

section

/-!
# A Bernstein inequality for entire functions of exponential type (Fact 4)

Zhou, Suzuki, arXiv:2611.05813, Fact 4 (p. 27): for a trigonometric polynomial `T` of degree `m`,
`‖T^{(r)}‖_∞ ≤ r! e m^r ‖T‖_∞` for `r = 1, 2`.

Here the statement is proved for an entire function `T` with `|T(s)| ≤ C₀ e^{σ |Im s|}` and
`|T| ≤ M` on the real axis (for a trigonometric polynomial of degree `m` one takes `σ = m`), which
also covers sums of exponentials with real, not necessarily integer, frequencies in `[-σ, σ]`:

* `|T(s)| ≤ M e^{σ |Im s|}` (Phragmén–Lindelöf in a half-plane, applied to `T(iz) e^{-σ z}`);
* `|T'(x)| ≤ e σ M` and `|T''(x)| ≤ 2 e σ² M` for real `x` (Cauchy's estimate on the circle of
  radius `1/σ`).
-/

open Complex Filter Asymptotics
open scoped Topology

namespace SampQueryLB.Dev.ExpType

/-- The growth bound in the closed upper half-plane. -/
lemma norm_le_upper {T : Complex → Complex} (hT : Differentiable Complex T) {σ C0 Mb : ℝ}
    (h0 : ∀ s : Complex, ‖T s‖ ≤ C0 * Real.exp (σ * |s.im|)) (hM : ∀ x : ℝ, ‖T x‖ ≤ Mb) (s : Complex)
    (hs : 0 ≤ s.im) : ‖T s‖ ≤ Mb * Real.exp (σ * |s.im|) := by
  obtain ⟨g, hg⟩ : ∃ g : Complex → Complex, g = fun z => T (I * z) * cexp (-(σ : Complex) * z) := ⟨_, rfl⟩
  have hgn : ∀ z : Complex, ‖g z‖ = ‖T (I * z)‖ * Real.exp (-σ * z.re) := by
    intro z
    rw [hg]
    show ‖T (I * z) * cexp (-(σ : Complex) * z)‖ = _
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp
  have hgd : Differentiable Complex g := by
    rw [hg]
    exact (hT.comp ((differentiable_const _).mul differentiable_id)).mul
      (((differentiable_const _).mul differentiable_id).cexp)
  have hbd : ∀ z : Complex, 0 ≤ z.re → ‖g z‖ ≤ C0 := by
    intro z hz
    rw [hgn]
    have h1 := h0 (I * z)
    have him : (I * z).im = z.re := by simp
    rw [him, abs_of_nonneg hz] at h1
    calc ‖T (I * z)‖ * Real.exp (-σ * z.re)
        ≤ C0 * Real.exp (σ * z.re) * Real.exp (-σ * z.re) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = C0 := by
          rw [mul_assoc, ← Real.exp_add]
          simp
  have key : ∀ z : Complex, 0 ≤ z.re → ‖g z‖ ≤ Mb := by
    intro z hz
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real hgd.diffContOnCl
      ⟨1, by norm_num, 0, ?_⟩ ?_ ?_ hz
    · refine IsBigO.of_bound C0 (eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_))
      have hw' : 0 ≤ w.re := le_of_lt hw
      simpa using hbd w hw'
    · exact isBoundedUnder_of_eventually_le (a := C0)
        ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => hbd x (by simpa using hx))
    · intro x
      rw [hgn]
      have e1 : I * ((x : Complex) * I) = ((-x : ℝ) : Complex) := by
        rw [mul_comm (x : Complex) I, ← mul_assoc, I_mul_I]
        simp
      have e2 : ((x : Complex) * I).re = 0 := by simp
      rw [e1, e2, mul_zero, Real.exp_zero, mul_one]
      exact hM (-x)
  have h2 := key (-I * s) (by simpa using hs)
  rw [hgn] at h2
  have e3 : I * (-I * s) = s := by
    rw [← mul_assoc, mul_neg, I_mul_I]
    simp
  have e4 : (-I * s).re = s.im := by simp
  rw [e3, e4] at h2
  rw [abs_of_nonneg hs]
  have h3 : ‖T s‖ = ‖T s‖ * Real.exp (-σ * s.im) * Real.exp (σ * s.im) := by
    rw [mul_assoc, ← Real.exp_add]
    simp
  rw [h3]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- **Growth bound.** An entire function of exponential type `σ`, bounded by `M` on the real axis,
is bounded by `M e^{σ |Im s|}`. -/
theorem norm_le_of_real_bound {T : Complex → Complex} (hT : Differentiable Complex T) {σ C0 Mb : ℝ}
    (h0 : ∀ s : Complex, ‖T s‖ ≤ C0 * Real.exp (σ * |s.im|)) (hM : ∀ x : ℝ, ‖T x‖ ≤ Mb) (s : Complex) :
    ‖T s‖ ≤ Mb * Real.exp (σ * |s.im|) := by
  by_cases hs : 0 ≤ s.im
  · exact norm_le_upper hT h0 hM s hs
  · have hT' : Differentiable Complex fun z : Complex => T (-z) := hT.comp differentiable_neg
    have h0' : ∀ z : Complex, ‖T (-z)‖ ≤ C0 * Real.exp (σ * |z.im|) := by
      intro z
      have h1 := h0 (-z)
      rwa [neg_im, abs_neg] at h1
    have hM' : ∀ x : ℝ, ‖T (-(x : Complex))‖ ≤ Mb := by
      intro x
      have h1 := hM (-x)
      rwa [ofReal_neg] at h1
    have h2 := norm_le_upper hT' h0' hM' (-s) (by
      rw [neg_im]
      linarith [not_le.1 hs])
    rwa [neg_neg, neg_im, abs_neg] at h2

/-- Cauchy's estimates at a real point, for a radius `1/σ'`. -/
lemma cauchy_aux {T : Complex → Complex} (hT : Differentiable Complex T) {σ C0 Mb : ℝ}
    (hMb : 0 ≤ Mb) (h0 : ∀ s : Complex, ‖T s‖ ≤ C0 * Real.exp (σ * |s.im|))
    (hM : ∀ x : ℝ, ‖T x‖ ≤ Mb) (x : ℝ) {σ' : ℝ} (hσ' : 0 < σ') (hle : σ ≤ σ') :
    ‖deriv T x‖ ≤ Real.exp 1 * σ' * Mb ∧
      ‖iteratedDeriv 2 T x‖ ≤ 2 * Real.exp 1 * σ' ^ 2 * Mb := by
  have hR : 0 < 1 / σ' := by positivity
  have hsph : ∀ z ∈ Metric.sphere (x : Complex) (1 / σ'), ‖T z‖ ≤ Mb * Real.exp 1 := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have h1 : |z.im| ≤ 1 / σ' := by
      have h2 : |(z - x).im| ≤ ‖z - x‖ := Complex.abs_im_le_norm _
      have h3 : (z - (x : Complex)).im = z.im := by simp
      rw [h3, hz] at h2
      exact h2
    have h4 : σ * |z.im| ≤ 1 := by
      calc σ * |z.im| ≤ σ' * (1 / σ') := mul_le_mul hle h1 (abs_nonneg _) hσ'.le
        _ = 1 := by field_simp
    exact (norm_le_of_real_bound hT h0 hM z).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) hMb)
  constructor
  · have h5 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hT.diffContOnCl hsph
    calc ‖deriv T x‖ ≤ Mb * Real.exp 1 / (1 / σ') := h5
      _ = Real.exp 1 * σ' * Mb := by field_simp
  · have h5 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR hT.diffContOnCl hsph
    calc ‖iteratedDeriv 2 T x‖ ≤ (Nat.factorial 2 : ℝ) * (Mb * Real.exp 1) / (1 / σ') ^ 2 := h5
      _ = 2 * Real.exp 1 * σ' ^ 2 * Mb := by
          have h6 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
          rw [h6]
          field_simp

lemma le_mul_of_forall_gt {a K σ : ℝ} (hK : 0 ≤ K)
    (h : ∀ σ' : ℝ, 0 < σ' → σ ≤ σ' → a ≤ K * σ') (hσ : 0 ≤ σ) : a ≤ K * σ := by
  rcases eq_or_lt_of_le hσ with h0 | hpos
  · rw [← h0, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := h (ε / (K + 1)) (by positivity) (by rw [← h0]; positivity)
    have h2 : K * (ε / (K + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · exact h σ hpos le_rfl

/-- **Bernstein's inequality** for the first two derivatives at a real point. -/
theorem norm_deriv_le {T : Complex → Complex} (hT : Differentiable Complex T) {σ C0 Mb : ℝ} (hσ : 0 ≤ σ)
    (hMb : 0 ≤ Mb) (h0 : ∀ s : Complex, ‖T s‖ ≤ C0 * Real.exp (σ * |s.im|))
    (hM : ∀ x : ℝ, ‖T x‖ ≤ Mb) (x : ℝ) :
    ‖deriv T x‖ ≤ Real.exp 1 * σ * Mb ∧
      ‖iteratedDeriv 2 T x‖ ≤ 2 * Real.exp 1 * σ ^ 2 * Mb := by
  have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  constructor
  · have h1 : ‖deriv T x‖ ≤ Real.exp 1 * Mb * σ :=
      le_mul_of_forall_gt (mul_nonneg he hMb) (fun σ' hσ' hle => by
        have h2 := (cauchy_aux hT hMb h0 hM x hσ' hle).1
        linarith [mul_comm (Real.exp 1 * σ') Mb, mul_assoc (Real.exp 1) σ' Mb,
          mul_assoc (Real.exp 1) Mb σ', mul_comm σ' Mb]) hσ
    linarith [mul_assoc (Real.exp 1) σ Mb, mul_assoc (Real.exp 1) Mb σ, mul_comm σ Mb]
  · rcases eq_or_lt_of_le hσ with h0' | hpos
    · have h1 : ‖iteratedDeriv 2 T x‖ ≤ 2 * Real.exp 1 * Mb * 0 := by
        refine le_mul_of_forall_gt (σ := 0) (by positivity) (fun σ' hσ' _ => ?_) le_rfl
        by_cases h1' : σ' ≤ 1
        · have h2 := (cauchy_aux hT hMb h0 hM x hσ' (by rw [← h0']; exact hσ'.le)).2
          have h3 : σ' ^ 2 ≤ σ' := by nlinarith
          have h4 : 2 * Real.exp 1 * σ' ^ 2 * Mb ≤ 2 * Real.exp 1 * Mb * σ' := by
            have h5 : 0 ≤ 2 * Real.exp 1 * Mb := by positivity
            nlinarith
          linarith
        · have h2 := (cauchy_aux hT hMb h0 hM x one_pos (by rw [← h0']; exact zero_le_one)).2
          have h5 : 0 ≤ 2 * Real.exp 1 * Mb := by positivity
          have h6 : (1 : ℝ) ≤ σ' := (not_le.1 h1').le
          nlinarith
      rw [← h0']
      simpa using h1
    · exact (cauchy_aux hT hMb h0 hM x hpos le_rfl).2

/-- The real form: if `f(t) = Re T(t)` on the real axis, then `|f'| ≤ e σ M` and
`|f''| ≤ 2 e σ² M`. -/
theorem real_deriv_bounds {T : Complex → Complex} (hT : Differentiable Complex T) {σ C0 Mb : ℝ} (hσ : 0 ≤ σ)
    (hMb : 0 ≤ Mb) (h0 : ∀ s : Complex, ‖T s‖ ≤ C0 * Real.exp (σ * |s.im|))
    (hM : ∀ x : ℝ, ‖T x‖ ≤ Mb) {f : ℝ → ℝ} (hf : ∀ t : ℝ, f t = (T t).re) (t : ℝ) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t ∧
      |deriv f t| ≤ Real.exp 1 * σ * Mb ∧ |deriv (deriv f) t| ≤ 2 * Real.exp 1 * σ ^ 2 * Mb := by
  have hfe : f = fun t : ℝ => (T t).re := funext hf
  have hd1 : ∀ t : ℝ, HasDerivAt f (deriv T t).re t := by
    intro t
    rw [hfe]
    exact (hT (t : Complex)).hasDerivAt.real_of_complex
  have hT' : Differentiable Complex (deriv T) := (hT.contDiff (n := 2)).differentiable_deriv_two
  have hfd : deriv f = fun t : ℝ => (deriv T t).re := funext fun t => (hd1 t).deriv
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv f) (deriv (deriv T) t).re t := by
    intro t
    rw [hfd]
    exact (hT' (t : Complex)).hasDerivAt.real_of_complex
  have hb := norm_deriv_le hT hσ hMb h0 hM t
  have e2 : iteratedDeriv 2 T = deriv (deriv T) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(hd1 t).deriv]
    exact hd1 t
  · rw [(hd2 t).deriv]
    exact hd2 t
  · rw [(hd1 t).deriv]
    exact (Complex.abs_re_le_norm _).trans hb.1
  · rw [(hd2 t).deriv]
    have h3 := hb.2
    rw [e2] at h3
    exact (Complex.abs_re_le_norm _).trans h3

end SampQueryLB.Dev.ExpType

end

-- ==================== P2M.SampQueryLB.Prop42.Rotation ====================

section

/-!
# The angular functions along simultaneous rotations (the bounds (23))

Zhou, Suzuki, arXiv:2611.05813, proof of Proposition 4.2 (p. 27). The angular function
`F = F_{i,p}` is homogeneous of degree `m_j = p K^{j-i}` in the direction `u_j`, so along a great
circle of the `j`-th sphere it is a trigonometric polynomial of degree at most `m_j`.

Here all the blocks rotate at once: `u_j(s) = cos(ω_j s) e_j + sin(ω_j s) f_j` with orthonormal
pairs `(e_j, f_j)` and real speeds `ω_j`. Then `s ↦ F(u(s))` extends to an entire function of
exponential type `σ = Σ_slots |ω| ≤ p S_i max_j |ω_j|`, and the Bernstein inequality gives
`|(F ∘ u)'| ≤ e σ M` and `|(F ∘ u)''| ≤ 2 e σ² M`, where `M` bounds `|F|` on the product of unit
spheres. This is (23) in the form used below: one derivative costs one factor `p S_i`.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Prop42

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## Slots -/

/-- The level of a slot of `ψ_i^{⊗p}`, as an element of `Lvl n`. -/
noncomputable def sl (i : Lvl n) (p : Deg n) (m : Fin (p.1 * S n i)) : Lvl n :=
  ⟨lvl i p m, Nat.lt_succ_of_le (lvl_le i p m)⟩

lemma le_sl (i : Lvl n) (p : Deg n) (m : Fin (p.1 * S n i)) : i ≤ sl i p m :=
  Fin.le_def.2 (le_lvl i p m)

lemma tensorPow_eq_prod (i : Lvl n) (p : Deg n) (u : Lvl n → Point n)
    (ι : Fin (p.1 * S n i) → Fin n) :
    tensorPow i p.1 u ι = ∏ m : Fin (p.1 * S n i), u (sl i p m) (ι m) := by
  unfold tensorPow
  refine Finset.prod_congr rfl fun m _ => ?_
  unfold extendDirs
  rw [dif_pos (show (i : ℕ) + slotLevel (KK n) ((m : ℕ) % S n i) < hh n + 1 from
    Nat.lt_succ_of_le (lvl_le i p m))]
  rfl

/-! ## The rotating family -/

/-- `u_j(s) = cos(ω_j s) e_j + sin(ω_j s) f_j`. -/
noncomputable def rotU (e f : Lvl n → Point n) (ω : Lvl n → ℝ) (s : ℝ) : Lvl n → Point n :=
  fun j => Real.cos (ω j * s) • e j + Real.sin (ω j * s) • f j

lemma rotU_apply (e f : Lvl n → Point n) (ω : Lvl n → ℝ) (s : ℝ) (j : Lvl n) (c : Fin n) :
    rotU e f ω s j c = Real.cos (ω j * s) * e j c + Real.sin (ω j * s) * f j c := rfl

lemma norm_rotU {e f : Lvl n → Point n} (ω : Lvl n → ℝ) (s : ℝ) {j : Lvl n}
    (he : ‖e j‖ = 1) (hf : ‖f j‖ = 1) (hef : ⟪e j, f j⟫ = 0) : ‖rotU e f ω s j‖ = 1 := by
  have h : ‖rotU e f ω s j‖ ^ 2 = 1 := by
    unfold rotU
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hef, he, hf, mul_zero, mul_zero, mul_zero, add_zero, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq _
  rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one]

/-- The complexification of `s ↦ F(u(s))`. -/
noncomputable def rotT (Ξ : Coef n) (i : Lvl n) (p : Deg n) (e f : Lvl n → Point n)
    (ω : Lvl n → ℝ) (s : Complex) : Complex :=
  ((Real.sqrt n * aa n i p : ℝ) : Complex) * ∑ ι : Fin (p.1 * S n i) → Fin n,
    ((Ξ ⟨(i, p), ι⟩ : ℝ) : Complex) * ∏ m : Fin (p.1 * S n i),
      (Complex.cos ((ω (sl i p m) : Complex) * s) * ((e (sl i p m) (ι m) : ℝ) : Complex) +
        Complex.sin ((ω (sl i p m) : Complex) * s) * ((f (sl i p m) (ι m) : ℝ) : Complex))

lemma differentiable_rotT (Ξ : Coef n) (i : Lvl n) (p : Deg n) (e f : Lvl n → Point n)
    (ω : Lvl n → ℝ) : Differentiable Complex (rotT Ξ i p e f ω) := by
  unfold rotT
  fun_prop

lemma rotT_ofReal (Ξ : Coef n) (i : Lvl n) (p : Deg n) (e f : Lvl n → Point n)
    (ω : Lvl n → ℝ) (s : ℝ) :
    rotT Ξ i p e f ω (s : Complex) = ((angF Ξ i p (rotU e f ω s) : ℝ) : Complex) := by
  have hfac : ∀ (ι : Fin (p.1 * S n i) → Fin n) (m : Fin (p.1 * S n i)),
      Complex.cos ((ω (sl i p m) : Complex) * (s : Complex)) * ((e (sl i p m) (ι m) : ℝ) : Complex) +
        Complex.sin ((ω (sl i p m) : Complex) * (s : Complex)) * ((f (sl i p m) (ι m) : ℝ) : Complex) =
      ((rotU e f ω s (sl i p m) (ι m) : ℝ) : Complex) := by
    intro ι m
    rw [rotU_apply]
    push_cast
    rfl
  have hprod : ∀ ι : Fin (p.1 * S n i) → Fin n,
      (∏ m : Fin (p.1 * S n i),
        (Complex.cos ((ω (sl i p m) : Complex) * (s : Complex)) * ((e (sl i p m) (ι m) : ℝ) : Complex) +
          Complex.sin ((ω (sl i p m) : Complex) * (s : Complex)) * ((f (sl i p m) (ι m) : ℝ) : Complex))) =
      ((tensorPow i p.1 (rotU e f ω s) ι : ℝ) : Complex) := by
    intro ι
    rw [tensorPow_eq_prod, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun m _ => hfac ι m
  unfold rotT angF
  rw [Complex.ofReal_mul (Real.sqrt n * aa n i p), Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [hprod ι, Complex.ofReal_mul]

/-! ## The a priori bound -/

lemma norm_cos_le (z : Complex) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h : Complex.cos z = (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2 := rfl
  have e1 : (z * Complex.I).re = -z.im := by simp
  have e2 : (-z * Complex.I).re = z.im := by simp
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, e1]
    exact Real.exp_le_exp.2 (neg_le_abs _)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, e2]
    exact Real.exp_le_exp.2 (le_abs_self _)
  have h3 := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  have h4 : ‖(2 : Complex)‖ = 2 := by simp
  rw [h, norm_div, h4, div_le_iff₀ two_pos]
  linarith

lemma norm_sin_le (z : Complex) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h : Complex.sin z =
      (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2 := rfl
  have e1 : (z * Complex.I).re = -z.im := by simp
  have e2 : (-z * Complex.I).re = z.im := by simp
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, e1]
    exact Real.exp_le_exp.2 (neg_le_abs _)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, e2]
    exact Real.exp_le_exp.2 (le_abs_self _)
  have h3 := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  have h4 : ‖(2 : Complex)‖ = 2 := by simp
  rw [h, norm_div, norm_mul, Complex.norm_I, mul_one, h4, div_le_iff₀ two_pos]
  linarith

lemma norm_factor_le (ω : ℝ) (s : Complex) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ‖Complex.cos ((ω : Complex) * s) * (a : Complex) + Complex.sin ((ω : Complex) * s) * (b : Complex)‖ ≤
      2 * Real.exp (|ω| * |s.im|) := by
  have him : ((ω : Complex) * s).im = ω * s.im := by simp
  have h1 := norm_cos_le ((ω : Complex) * s)
  have h2 := norm_sin_le ((ω : Complex) * s)
  rw [him, abs_mul] at h1 h2
  have h3 : ‖Complex.cos ((ω : Complex) * s) * (a : Complex)‖ ≤ ‖Complex.cos ((ω : Complex) * s)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) ha
  have h4 : ‖Complex.sin ((ω : Complex) * s) * (b : Complex)‖ ≤ ‖Complex.sin ((ω : Complex) * s)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) hb
  have h5 := norm_add_le (Complex.cos ((ω : Complex) * s) * (a : Complex))
    (Complex.sin ((ω : Complex) * s) * (b : Complex))
  linarith

lemma abs_coord_le {v : Point n} (hv : ‖v‖ ≤ 1) (c : Fin n) : |v c| ≤ 1 :=
  (PiLp.norm_apply_le v c).trans hv

/-- The exponential type of the rotating family: `σ = Σ_slots |ω|`. -/
noncomputable def rotSigma (i : Lvl n) (p : Deg n) (ω : Lvl n → ℝ) : ℝ :=
  ∑ m : Fin (p.1 * S n i), |ω (sl i p m)|

lemma rotSigma_nonneg (i : Lvl n) (p : Deg n) (ω : Lvl n → ℝ) : 0 ≤ rotSigma i p ω :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma rotSigma_le (i : Lvl n) (p : Deg n) {ω : Lvl n → ℝ} {W : ℝ}
    (hW : ∀ j, i ≤ j → |ω j| ≤ W) : rotSigma i p ω ≤ (p.1 : ℝ) * S n i * W := by
  unfold rotSigma
  have h := Finset.sum_le_sum fun (m : Fin (p.1 * S n i)) (_ : m ∈ Finset.univ) =>
    hW (sl i p m) (le_sl i p m)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  exact h

lemma norm_rotT_le (Ξ : Coef n) (i : Lvl n) (p : Deg n) {e f : Lvl n → Point n}
    (ω : Lvl n → ℝ) (he : ∀ j, i ≤ j → ‖e j‖ ≤ 1) (hf : ∀ j, i ≤ j → ‖f j‖ ≤ 1) (s : Complex) :
    ‖rotT Ξ i p e f ω s‖ ≤
      (|Real.sqrt n * aa n i p| * ∑ ι : Fin (p.1 * S n i) → Fin n,
        |Ξ ⟨(i, p), ι⟩| * 2 ^ (p.1 * S n i)) * Real.exp (rotSigma i p ω * |s.im|) := by
  unfold rotT
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ι _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ m : Fin (p.1 * S n i),
        ‖Complex.cos ((ω (sl i p m) : Complex) * s) * ((e (sl i p m) (ι m) : ℝ) : Complex) +
          Complex.sin ((ω (sl i p m) : Complex) * s) * ((f (sl i p m) (ι m) : ℝ) : Complex)‖
      ≤ ∏ m : Fin (p.1 * S n i), (2 * Real.exp (|ω (sl i p m)| * |s.im|)) :=
        Finset.prod_le_prod (fun m _ => norm_nonneg _) fun m _ =>
          norm_factor_le _ s (abs_coord_le (he _ (le_sl i p m)) _)
            (abs_coord_le (hf _ (le_sl i p m)) _)
    _ = 2 ^ (p.1 * S n i) * Real.exp (rotSigma i p ω * |s.im|) := by
        unfold rotSigma
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, Finset.sum_mul]

/-! ## The derivative bounds -/

/-- **The bounds (23) along a simultaneous rotation.** If `|F| ≤ M` on the product of unit
spheres, the curve `u(s)` stays on it and the speeds are at most `W`, then `s ↦ F(u(s))` has first
derivative at most `e (p S_i W) M` and second derivative at most `2 e (p S_i W)² M`. -/
theorem rot_bounds (Ξ : Coef n) (i : Lvl n) (p : Deg n) {e f : Lvl n → Point n}
    (ω : Lvl n → ℝ) {Mb W : ℝ} (he : ∀ j, i ≤ j → ‖e j‖ ≤ 1) (hf : ∀ j, i ≤ j → ‖f j‖ ≤ 1)
    (hunit : ∀ s : ℝ, ∀ j, i ≤ j → ‖rotU e f ω s j‖ = 1)
    (hM : ∀ u : Lvl n → Point n, (∀ j, i ≤ j → ‖u j‖ = 1) → |angF Ξ i p u| ≤ Mb)
    (hW : ∀ j, i ≤ j → |ω j| ≤ W) (t : ℝ) :
    HasDerivAt (fun s : ℝ => angF Ξ i p (rotU e f ω s))
        (deriv (fun s : ℝ => angF Ξ i p (rotU e f ω s)) t) t ∧
      HasDerivAt (deriv fun s : ℝ => angF Ξ i p (rotU e f ω s))
        (deriv (deriv fun s : ℝ => angF Ξ i p (rotU e f ω s)) t) t ∧
      |deriv (fun s : ℝ => angF Ξ i p (rotU e f ω s)) t| ≤
        Real.exp 1 * ((p.1 : ℝ) * S n i * W) * Mb ∧
      |deriv (deriv fun s : ℝ => angF Ξ i p (rotU e f ω s)) t| ≤
        2 * Real.exp 1 * ((p.1 : ℝ) * S n i * W) ^ 2 * Mb := by
  have hMb : 0 ≤ Mb := (abs_nonneg _).trans (hM (rotU e f ω 0) (hunit 0))
  have hreal : ∀ x : ℝ, ‖rotT Ξ i p e f ω (x : Complex)‖ ≤ Mb := by
    intro x
    rw [rotT_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact hM _ (hunit x)
  have hre : ∀ s : ℝ, (fun s : ℝ => angF Ξ i p (rotU e f ω s)) s =
      (rotT Ξ i p e f ω (s : Complex)).re := by
    intro s
    rw [rotT_ofReal, Complex.ofReal_re]
  obtain ⟨h1, h2, h3, h4⟩ := ExpType.real_deriv_bounds (differentiable_rotT Ξ i p e f ω)
    (rotSigma_nonneg i p ω) hMb (norm_rotT_le Ξ i p ω he hf) hreal hre t
  have hσ := rotSigma_le i p hW
  have hσ0 := rotSigma_nonneg i p ω
  have he1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  refine ⟨h1, h2, h3.trans ?_, h4.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ he1) hMb
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ0 hσ 2) (by positivity)) hMb

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Prop42.Net ====================

section

/-!
# Nets of the unit ball by volume comparison

Zhou, Suzuki, arXiv:2611.05813, proof of Proposition 4.2 (1) (p. 28): each sphere carries a
`δ`-net with at most `(C/δ)^n` points, by volume comparison.

A `δ`-separated subset of the unit ball of a `d`-dimensional normed space has at most
`(1 + 2/δ)^d` points, because the balls of radius `δ/2` about its points are disjoint and lie in
the ball of radius `1 + δ/2`. A separated subset of maximal cardinality of a set `A` is a `δ`-net
of `A`.
-/

open MeasureTheory Metric Module

namespace SampQueryLB.Dev.Prop42

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A `δ`-separated finite subset of the unit ball has at most `(1 + 2/δ)^d` points. -/
lemma card_le_of_separated (μ : Measure E) [μ.IsAddHaarMeasure] {δ : ℝ} (hδ : 0 < δ)
    (N : Finset E) (hN : ∀ a ∈ N, ‖a‖ ≤ 1)
    (hsep : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → δ < ‖a - b‖) :
    (N.card : ℝ) ≤ (1 + 2 / δ) ^ finrank ℝ E := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = finrank ℝ E := ⟨_, rfl⟩
  rw [← hd]
  have hdisj : (↑N : Set E).PairwiseDisjoint fun a => ball a (δ / 2) := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 fun x hxa hxb => ?_
    rw [mem_ball, dist_eq_norm] at hxa hxb
    have h1 := hsep a ha b hb hab
    have h2 : ‖a - b‖ ≤ ‖x - b‖ + ‖x - a‖ := by
      have e : a - b = (x - b) - (x - a) := by abel
      rw [e]
      exact norm_sub_le _ _
    linarith
  have hsub : (Set.iUnion fun a => Set.iUnion fun (_ : a ∈ N) => ball a (δ / 2)) ⊆
      ball (0 : E) (1 + δ / 2) := by
    intro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    rw [mem_ball, dist_eq_norm] at hxa
    rw [mem_ball, dist_zero_right]
    have h1 := hN a ha
    have h2 : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by
      have e : x = (x - a) + a := by abel
      calc ‖x‖ = ‖(x - a) + a‖ := by rw [← e]
        _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
    linarith
  have hmeas : μ (Set.iUnion fun a => Set.iUnion fun (_ : a ∈ N) => ball a (δ / 2)) =
      ∑ a ∈ N, μ (ball a (δ / 2)) :=
    measure_biUnion_finset hdisj fun a _ => measurableSet_ball
  have hle := measure_mono (μ := μ) hsub
  have hball : ∀ a ∈ N, μ (ball a (δ / 2)) = ENNReal.ofReal ((δ / 2) ^ d) * μ (ball 0 1) :=
    fun a _ => by
      rw [hd]
      exact Measure.addHaar_ball_of_pos μ a (by positivity)
  have hbig : μ (ball (0 : E) (1 + δ / 2)) =
      ENNReal.ofReal ((1 + δ / 2) ^ d) * μ (ball 0 1) := by
    rw [hd]
    exact Measure.addHaar_ball_of_pos μ 0 (by positivity)
  rw [hmeas, Finset.sum_congr rfl hball, Finset.sum_const, nsmul_eq_mul, hbig] at hle
  have hB0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hBt : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h3
  have hm : 0 < (μ (ball (0 : E) 1)).toReal := ENNReal.toReal_pos hB0 hBt
  have h4 : (N.card : ℝ) * (δ / 2) ^ d ≤ (1 + δ / 2) ^ d := by
    refine le_of_mul_le_mul_right ?_ hm
    rw [mul_assoc]
    exact h3
  have h5 : (1 + 2 / δ) ^ d = (1 + δ / 2) ^ d / (δ / 2) ^ d := by
    have e1 : 2 / δ * (δ / 2) = 1 := by
      rw [div_mul_div_comm, mul_comm, div_self (by positivity)]
    have e2 : 1 + 2 / δ = (1 + δ / 2) / (δ / 2) := by
      rw [eq_div_iff (by positivity), add_mul, one_mul, e1]
      ring
    rw [e2, div_pow]
  rw [h5, le_div_iff₀ (by positivity)]
  exact h4

open Classical in
/-- Every subset `A` of the unit ball has a `δ`-net of at most `(1 + 2/δ)^d` points of `A`. -/
theorem exists_net (μ : Measure E) [μ.IsAddHaarMeasure] {δ : ℝ} (hδ : 0 < δ) (A : Set E)
    (hA : ∀ a ∈ A, ‖a‖ ≤ 1) :
    ∃ N : Finset E, (∀ a ∈ N, a ∈ A) ∧ (N.card : ℝ) ≤ (1 + 2 / δ) ^ finrank ℝ E ∧
      ∀ u ∈ A, ∃ u' ∈ N, ‖u - u'‖ ≤ δ := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌊(1 + 2 / δ) ^ finrank ℝ E⌋₊ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Prop, P = fun k => ∃ N : Finset E, (∀ a ∈ N, a ∈ A) ∧
      (∀ a ∈ N, ∀ b ∈ N, a ≠ b → δ < ‖a - b‖) ∧ N.card = k := ⟨_, rfl⟩
  have hPB : ∀ k, P k → k ≤ B := by
    intro k hk
    rw [hP] at hk
    obtain ⟨N, hNA, hsep, hk'⟩ := hk
    rw [hB, ← hk']
    exact Nat.le_floor (card_le_of_separated μ hδ N (fun a ha => hA a (hNA a ha)) hsep)
  have hP0 : P 0 := by
    rw [hP]
    exact ⟨∅, fun a ha => absurd ha (Finset.notMem_empty a),
      fun a ha => absurd ha (Finset.notMem_empty a), rfl⟩
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, k0 = Nat.findGreatest P B := ⟨_, rfl⟩
  have hspec : P k0 := by
    rw [hk0]
    exact Nat.findGreatest_spec (Nat.zero_le B) hP0
  have hspec' := hspec
  rw [hP] at hspec'
  obtain ⟨N, hNA, hsep, hcard⟩ := hspec'
  refine ⟨N, hNA, card_le_of_separated μ hδ N (fun a ha => hA a (hNA a ha)) hsep,
    fun u hu => ?_⟩
  by_contra hcon
  have hfar : ∀ u' ∈ N, δ < ‖u - u'‖ := fun u' hu' => by
    by_contra h
    exact hcon ⟨u', hu', not_lt.1 h⟩
  have huN : u ∉ N := fun h => by
    have h1 := hfar u h
    rw [sub_self, norm_zero] at h1
    linarith
  have hP' : P (N.card + 1) := by
    rw [hP]
    refine ⟨insert u N, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.1 ha with h | h
      · rw [h]
        exact hu
      · exact hNA a h
    · intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with h | h <;> rcases Finset.mem_insert.1 hb with h' | h'
      · exact absurd (h.trans h'.symm) hab
      · rw [h]
        exact hfar b h'
      · rw [h', norm_sub_rev]
        exact hfar a h
      · exact hsep a h b h' hab
    · rw [Finset.card_insert_eq_ite, if_neg huN]
  exact Nat.findGreatest_is_greatest (by rw [hcard, hk0]; exact Nat.lt_succ_self _)
    (hPB _ hP') hP'

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Prop42.SupNet ====================

section

/-!
# The supremum of an angular function is controlled by a net

Zhou, Suzuki, arXiv:2611.05813, proof of Proposition 4.2 (1) (p. 28): with a `δ`-net in each of
the `h - i + 1` spheres, `δ` of order `1/(p S_i)`, the supremum `M` of `|F_{i,p}|` over the product
of spheres satisfies `M ≤ max_N |F_{i,p}| + M/2`, hence `M ≤ 2 max_N |F_{i,p}|`.

A point of the product of spheres is joined to a net point by rotating all the blocks at once
along arcs of great circles; the angle of an arc is at most `π/2` times the chordal distance
(Jordan's inequality), and the derivative along the rotation is bounded by `rot_bounds`.
-/

open scoped RealInnerProductSpace

open MeasureTheory

namespace SampQueryLB.Dev.Prop42

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

/-! ## Arcs of great circles -/

section Arc

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma norm_cos_sin {e f : F} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0) (a : ℝ) :
    ‖Real.cos a • e + Real.sin a • f‖ = 1 := by
  have h : ‖Real.cos a • e + Real.sin a • f‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hef, he, hf, mul_zero, mul_zero, mul_zero, add_zero, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq _
  rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one]

/-- Two unit vectors at distance at most `1` are joined by an arc `θ ↦ cos θ u' + sin θ f` of
angle at most `π/2` times their distance. -/
lemma exists_arc {u u' : F} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hd : ‖u - u'‖ ≤ 1) :
    ∃ (f : F) (θ : ℝ), 0 ≤ θ ∧ θ ≤ Real.pi / 2 * ‖u - u'‖ ∧ ‖f‖ ≤ 1 ∧
      (∀ s : ℝ, ‖Real.cos (θ * s) • u' + Real.sin (θ * s) • f‖ = 1) ∧
      Real.cos θ • u' + Real.sin θ • f = u := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ⟪u', u⟫ := ⟨_, rfl⟩
  have hdist : ‖u - u'‖ ^ 2 = 2 - 2 * c := by
    rw [norm_sub_sq_real, hu, hu', real_inner_comm u' u, ← hc]
    ring
  have hc1 : c ≤ 1 := by
    have h1 := abs_real_inner_le_norm u' u
    rw [hu, hu', ← hc, mul_one] at h1
    exact (le_abs_self c).trans h1
  have hc0 : 1 / 2 ≤ c := by
    have h0 := norm_nonneg (u - u')
    have h1 : ‖u - u'‖ ^ 2 ≤ 1 := pow_le_one₀ h0 hd
    linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.arccos c := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    exact Real.arccos_nonneg c
  have hθπ : θ ≤ Real.pi / 2 := by
    rw [hθ]
    exact Real.arccos_le_pi_div_two.2 (by linarith)
  have hcos : Real.cos θ = c := by
    rw [hθ]
    exact Real.cos_arccos (by linarith) hc1
  have hsin : Real.sin θ = Real.sqrt (1 - c ^ 2) := by
    rw [hθ]
    exact Real.sin_arccos c
  have hpi := Real.pi_pos
  have hangle : θ ≤ Real.pi / 2 * ‖u - u'‖ := by
    have hj := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    have hs0 : 0 ≤ Real.sin (θ / 2) := le_trans (by positivity) hj
    have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (θ / 2)
      have h2 := Real.sin_sq_add_cos_sq (θ / 2)
      have h3 : 2 * (θ / 2) = θ := by ring
      rw [h3] at h1
      linarith
    have hsq : (2 * Real.sin (θ / 2)) ^ 2 = ‖u - u'‖ ^ 2 := by
      rw [hdist, ← hcos, hcos2]
      ring
    have h2s : 2 * Real.sin (θ / 2) = ‖u - u'‖ := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sin (θ / 2)), hsq,
        Real.sqrt_sq (norm_nonneg _)]
    have h4 : θ ≤ Real.pi * Real.sin (θ / 2) := by
      have h5 : 2 / Real.pi * (θ / 2) = θ / Real.pi := by
        rw [div_mul_div_comm, mul_comm 2 θ, mul_div_mul_right _ _ (two_ne_zero)]
      rw [h5, div_le_iff₀ hpi] at hj
      linarith
    rw [← h2s]
    linarith
  obtain ⟨w, hw⟩ : ∃ w : F, w = u - c • u' := ⟨_, rfl⟩
  have hw_orth : ⟪u', w⟫ = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu', ← hc]
    ring
  have hw_norm : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    rw [hw, norm_sub_sq_real, real_inner_smul_right, real_inner_comm u' u, ← hc, norm_smul, hu,
      hu', Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hw_sin : ‖w‖ = Real.sin θ := by
    rw [hsin, ← hw_norm, Real.sqrt_sq (norm_nonneg _)]
  have hu_eq : u = c • u' + w := by
    rw [hw]
    abel
  by_cases hw0 : w = 0
  · have hc_one : c = 1 := by
      have h1 : 1 - c ^ 2 = 0 := by
        rw [← hw_norm, hw0, norm_zero]
        ring
      have h2 : (1 - c) * (1 + c) = 0 := by
        rw [← h1]
        ring
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · exfalso
        linarith
    refine ⟨0, 0, le_rfl, by positivity, by simp, fun s => ?_, ?_⟩
    · rw [zero_mul, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, hu']
    · rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, hu_eq, hw0, hc_one,
        one_smul, add_zero]
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hfn : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
    refine ⟨‖w‖⁻¹ • w, θ, hθ0, hangle, hfn.le, fun s => ?_, ?_⟩
    · exact norm_cos_sin hu' hfn (by rw [real_inner_smul_right, hw_orth, mul_zero]) _
    · rw [hcos, ← hw_sin, smul_smul, mul_inv_cancel₀ hwpos.ne', one_smul]
      exact hu_eq.symm

end Arc

variable {n : ℕ}

/-! ## The angular function as a polynomial in the directions -/

lemma angF_eq (Ξ : Coef n) (i : Lvl n) (p : Deg n) (u : Lvl n → Point n) :
    angF Ξ i p u = Real.sqrt n * aa n i p * ∑ ι : Fin (p.1 * S n i) → Fin n,
      Ξ ⟨(i, p), ι⟩ * ∏ m : Fin (p.1 * S n i), u (sl i p m) (ι m) := by
  unfold angF
  simp only [tensorPow_eq_prod]

/-- `F_{i,p}` depends only on the directions of the levels `≥ i`. -/
lemma angF_congr (Ξ : Coef n) (i : Lvl n) (p : Deg n) {u u' : Lvl n → Point n}
    (h : ∀ j, i ≤ j → u j = u' j) : angF Ξ i p u = angF Ξ i p u' := by
  have hp : ∀ ι : Fin (p.1 * S n i) → Fin n,
      ∏ m : Fin (p.1 * S n i), u (sl i p m) (ι m) =
        ∏ m : Fin (p.1 * S n i), u' (sl i p m) (ι m) := fun ι =>
    Finset.prod_congr rfl fun m _ => by rw [h _ (le_sl i p m)]
  rw [angF_eq, angF_eq]
  simp only [hp]

lemma continuous_angF (Ξ : Coef n) (i : Lvl n) (p : Deg n) : Continuous (angF Ξ i p) := by
  have h : angF Ξ i p = fun u : Lvl n → Point n => Real.sqrt n * aa n i p *
      ∑ ι : Fin (p.1 * S n i) → Fin n,
        Ξ ⟨(i, p), ι⟩ * ∏ m : Fin (p.1 * S n i),
          (EuclideanSpace.proj (ι m) : Point n →L[ℝ] ℝ) (u (sl i p m)) :=
    funext (angF_eq Ξ i p)
  rw [h]
  refine continuous_const.mul (continuous_finset_sum _ fun ι _ =>
    continuous_const.mul (continuous_finset_prod _ fun m _ => ?_))
  exact (EuclideanSpace.proj (ι m) : Point n →L[ℝ] ℝ).continuous.comp
    (continuous_apply (sl i p m))

lemma card_levels_ge (i : Lvl n) :
    (Finset.univ.filter fun j : Lvl n => i ≤ j).card = hh n - i + 1 := by
  have h : (Finset.univ.filter fun j : Lvl n => i ≤ j) = Finset.Ici i := by
    ext j
    simp
  rw [h, Fin.card_Ici]
  have h1 := i.2
  omega

/-! ## The net -/

/-- **The net step of Proposition 4.2 (1).** There is a finite set `N` of points of the product
of spheres, with at most `(1 + 2 e π p S_i)^{n (h-i+1)}` points and independent of `Ξ`, such that
a bound `L` for `|F_{i,p}|` on `N` gives the bound `2L` on the whole product of spheres. -/
theorem exists_sup_net (hn : 1 ≤ n) (i : Lvl n) (p : Deg n) :
    ∃ Nn : Finset (Lvl n → Point n),
      (Nn.card : ℝ) ≤
        ((1 + 2 * (Real.exp 1 * Real.pi * ((p.1 : ℝ) * S n i))) ^ n) ^ (hh n - i + 1) ∧
      (∀ u' ∈ Nn, ∀ j, i ≤ j → ‖u' j‖ = 1) ∧
      ∀ (Ξ : Coef n) (L : ℝ), (∀ u' ∈ Nn, |angF Ξ i p u'| ≤ L) →
        ∀ u : Lvl n → Point n, (∀ j, i ≤ j → ‖u j‖ = 1) → |angF Ξ i p u| ≤ 2 * L := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Real.exp 1 * Real.pi * ((p.1 : ℝ) * S n i) := ⟨_, rfl⟩
  have hpS : (1 : ℝ) ≤ (p.1 : ℝ) * S n i := by
    have h1 : 1 ≤ p.1 * S n i :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := four_le_deg p; omega) (S_pos n i).ne')
    exact_mod_cast h1
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpi1 : (1 : ℝ) ≤ Real.pi := by
    have h := Real.pi_gt_three
    linarith
  have hD1 : 1 ≤ D := by
    rw [hD]
    have h1 : (1 : ℝ) ≤ Real.exp 1 * Real.pi := by
      have h2 := mul_le_mul he1 hpi1 zero_le_one (by linarith : (0 : ℝ) ≤ Real.exp 1)
      linarith
    have h3 := mul_le_mul h1 hpS zero_le_one (by linarith : (0 : ℝ) ≤ Real.exp 1 * Real.pi)
    linarith
  have hD0 : D ≠ 0 := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / D := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    have h : 0 < D := by linarith
    positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by linarith)]
    exact hD1
  obtain ⟨N, hNs, hNcard, hNnet⟩ := exists_net (volume : Measure (Point n)) hδ0
    (Metric.sphere (0 : Point n) 1) (fun a ha => by
      rw [mem_sphere_zero_iff_norm] at ha
      rw [ha])
  rw [finrank_euclideanSpace_fin] at hNcard
  have h2δ : 1 + 2 / δ = 1 + 2 * D := by
    rw [hδ, one_div, div_inv_eq_mul]
  rw [h2δ, hD] at hNcard
  obtain ⟨e0, he0⟩ : ∃ e0 : Point n, ‖e0‖ = 1 := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  refine ⟨Fintype.piFinset fun j : Lvl n => if i ≤ j then N else {e0}, ?_, ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    have h1 : ∀ j : Lvl n, (((if i ≤ j then N else {e0} : Finset (Point n)).card : ℕ) : ℝ) =
        if i ≤ j then (N.card : ℝ) else 1 := by
      intro j
      by_cases hj : i ≤ j
      · rw [if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj, Finset.card_singleton, Nat.cast_one]
    rw [Nat.cast_prod, Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const, one_pow, mul_one, card_levels_ge]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hNcard _
  · intro u' hu' j hj
    have h1 := Fintype.mem_piFinset.1 hu' j
    rw [if_pos hj] at h1
    exact mem_sphere_zero_iff_norm.1 (hNs _ h1)
  · intro Ξ L hL u hu
    have hcont : Continuous fun v : Lvl n → Point n => |angF Ξ i p v| :=
      (continuous_angF Ξ i p).abs
    have hK : IsCompact (Set.univ.pi fun _ : Lvl n => Metric.sphere (0 : Point n) 1) :=
      isCompact_univ_pi fun _ => isCompact_sphere 0 1
    have hKne : (Set.univ.pi fun _ : Lvl n => Metric.sphere (0 : Point n) 1).Nonempty :=
      ⟨fun _ => e0, fun j _ => mem_sphere_zero_iff_norm.2 he0⟩
    obtain ⟨us, hus, hmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
    have hus1 : ∀ j, ‖us j‖ = 1 := fun j => mem_sphere_zero_iff_norm.1 (hus j (Set.mem_univ j))
    obtain ⟨Ms, hMs⟩ : ∃ Ms : ℝ, Ms = |angF Ξ i p us| := ⟨_, rfl⟩
    have hM : ∀ v : Lvl n → Point n, (∀ j, i ≤ j → ‖v j‖ = 1) → |angF Ξ i p v| ≤ Ms := by
      intro v hv
      have h1 : (fun j => if i ≤ j then v j else us j) ∈
          Set.univ.pi fun _ : Lvl n => Metric.sphere (0 : Point n) 1 := by
        intro j _
        rw [mem_sphere_zero_iff_norm]
        by_cases hj : i ≤ j
        · show ‖(if i ≤ j then v j else us j)‖ = 1
          rw [if_pos hj]
          exact hv j hj
        · show ‖(if i ≤ j then v j else us j)‖ = 1
          rw [if_neg hj]
          exact hus1 j
      have h2 : |angF Ξ i p (fun j => if i ≤ j then v j else us j)| ≤ |angF Ξ i p us| := hmax h1
      have h3 : angF Ξ i p (fun j => if i ≤ j then v j else us j) = angF Ξ i p v :=
        angF_congr Ξ i p fun j hj => if_pos hj
      rw [h3] at h2
      rw [hMs]
      exact h2
    have hnear : ∀ j : Lvl n, ∃ a ∈ N, ‖us j - a‖ ≤ δ := fun j =>
      hNnet (us j) (mem_sphere_zero_iff_norm.2 (hus1 j))
    choose a haN hadist using hnear
    obtain ⟨u', hu'⟩ : ∃ u' : Lvl n → Point n, u' = fun j => if i ≤ j then a j else e0 :=
      ⟨_, rfl⟩
    have hu'eq : ∀ j, i ≤ j → u' j = a j := fun j hj => by
      rw [hu']
      exact if_pos hj
    have hu'mem : u' ∈ Fintype.piFinset fun j : Lvl n => if i ≤ j then N else {e0} := by
      rw [Fintype.mem_piFinset]
      intro j
      by_cases hj : i ≤ j
      · rw [if_pos hj, hu'eq j hj]
        exact haN j
      · have e : u' j = e0 := by
          rw [hu']
          exact if_neg hj
        rw [if_neg hj, e]
        exact Finset.mem_singleton_self e0
    have hu'1 : ∀ j, i ≤ j → ‖u' j‖ = 1 := fun j hj => by
      rw [hu'eq j hj]
      exact mem_sphere_zero_iff_norm.1 (hNs _ (haN j))
    have harc : ∀ j : Lvl n, ∃ (f : Point n) (θ : ℝ), i ≤ j →
        (0 ≤ θ ∧ θ ≤ Real.pi / 2 * δ ∧ ‖f‖ ≤ 1 ∧
          (∀ s : ℝ, ‖Real.cos (θ * s) • u' j + Real.sin (θ * s) • f‖ = 1) ∧
          Real.cos θ • u' j + Real.sin θ • f = us j) := by
      intro j
      by_cases hj : i ≤ j
      · have hdj : ‖us j - u' j‖ ≤ δ := by
          rw [hu'eq j hj]
          exact hadist j
        obtain ⟨f, θ, h1, h2, h3, h4, h5⟩ := exists_arc (hus1 j) (hu'1 j hj) (hdj.trans hδ1)
        exact ⟨f, θ, fun _ => ⟨h1, h2.trans (mul_le_mul_of_nonneg_left hdj (by positivity)),
          h3, h4, h5⟩⟩
      · exact ⟨0, 0, fun h => absurd h hj⟩
    choose f θ hfθ using harc
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = Real.pi / 2 * δ := ⟨_, rfl⟩
    have hrot := rot_bounds Ξ i p (e := u') (f := f) θ (Mb := Ms) (W := W)
      (fun j hj => (hu'1 j hj).le) (fun j hj => (hfθ j hj).2.2.1)
      (fun s j hj => (hfθ j hj).2.2.2.1 s) hM
      (fun j hj => by
        rw [abs_of_nonneg (hfθ j hj).1, hW]
        exact (hfθ j hj).2.1)
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s : ℝ => angF Ξ i p (rotU u' f θ s) := ⟨_, rfl⟩
    have hgd : ∀ t : ℝ, HasDerivAt g (deriv g t) t := fun t => by
      rw [hg]
      exact (hrot t).1
    have hgb : ∀ t : ℝ, |deriv g t| ≤ Real.exp 1 * ((p.1 : ℝ) * S n i * W) * Ms := fun t => by
      rw [hg]
      exact (hrot t).2.2.1
    have hg0 : g 0 = angF Ξ i p u' := by
      rw [hg]
      refine angF_congr Ξ i p fun j _ => ?_
      show Real.cos (θ j * 0) • u' j + Real.sin (θ j * 0) • f j = u' j
      rw [mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    have hg1 : g 1 = angF Ξ i p us := by
      rw [hg]
      refine angF_congr Ξ i p fun j hj => ?_
      show Real.cos (θ j * 1) • u' j + Real.sin (θ j * 1) • f j = us j
      rw [mul_one]
      exact (hfθ j hj).2.2.2.2
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope g zero_lt_one
      (continuous_iff_continuousAt.2 fun t => (hgd t).continuousAt).continuousOn
      (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
    have hWv : Real.exp 1 * ((p.1 : ℝ) * S n i * W) = 1 / 2 := by
      rw [hW, hδ]
      calc Real.exp 1 * ((p.1 : ℝ) * S n i * (Real.pi / 2 * (1 / D)))
          = Real.exp 1 * Real.pi * ((p.1 : ℝ) * S n i) / (D * 2) := by ring
        _ = D / (D * 2) := by rw [← hD]
        _ = 1 / 2 := by rw [← div_div, div_self hD0]
    have hdiff : |g 1 - g 0| ≤ Ms / 2 := by
      have h1 : g 1 - g 0 = deriv g c := by
        rw [hc]
        ring
      have h2 := hgb c
      rw [hWv] at h2
      rw [h1]
      linarith
    have hLu : |angF Ξ i p u'| ≤ L := hL u' hu'mem
    have hfin : Ms ≤ 2 * L := by
      have h1 : Ms = |g 1| := by rw [hg1, hMs]
      have h2 : |g 1| ≤ |g 0| + |g 1 - g 0| := by
        have h3 := abs_add_le (g 0) (g 1 - g 0)
        rwa [add_sub_cancel] at h3
      have h4 : |g 0| ≤ L := by
        rw [hg0]
        exact hLu
      linarith
    exact (hM u hu).trans hfin

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Prop42.Admissible ====================

section

/-!
# Proposition 4.2 (1): the admissible event has probability at least `1 - 2(h+1)P e^{-n}`

Zhou, Suzuki, arXiv:2611.05813, Proposition 4.2 (1) (pp. 27–28).

For a fixed point `u` of the product of spheres, `F^Ξ_{i,p}(u) = ⟨Ξ, w⟩` with `‖w‖ ≤ √n a_{i,p}`,
so `P(|F^Ξ_{i,p}(u)| ≥ s) ≤ 2 exp(-s² / (2 n a²))`. With the threshold
`t = C_f n a √(b ℓ)`, `b = h - i + 1`, `ℓ = log(2 P S_i)`, and `s = t/2`, this is
`2 exp(-C_f² n b ℓ / 8)`. The net of `exists_sup_net` has at most
`(1 + 2 e π p S_i)^{n b} ≤ (2 P S_i)^{2 n b} = exp(2 n b ℓ)` points, and a bound `t/2` on the net
gives the bound `t` everywhere. Hence, for `C_f ≥ 5`, each pair `(i, p)` contributes at most
`2 exp(-n)`, and there are at most `(h+1) P` pairs.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace SampQueryLB.Dev.Prop42

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gauss OAI.LogConcaveSampling

/-! ## The Gaussian tail of a linear functional -/

section Tail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma map_inner_std (u : E) :
    (stdGaussian E).map (fun G : E => ⟪G, u⟫) = gaussianReal 0 (Real.toNNReal (‖u‖ ^ 2)) := by
  have hfun : (fun G : E => ⟪G, u⟫) = ⇑(innerSL ℝ u) := by
    funext G
    rw [innerSL_apply_apply, real_inner_comm]
  have hgl : HasGaussianLaw (⇑(innerSL ℝ u)) (stdGaussian E) := by
    have h := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun (innerSL ℝ u)
    simpa using h
  rw [hfun, hgl.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm]

/-- `P(|⟨G, b⟩| ≥ s) ≤ 2 e^{-s²/(2B²)}` for `‖b‖ ≤ B`. -/
lemma std_abs_inner_ge_le (b : E) {B s : ℝ} (hb : ‖b‖ ≤ B) (hs : 0 < s) :
    stdGaussian E {G : E | s ≤ |⟪G, b⟫|} ≤
      ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * B ^ 2))) := by
  have hset : {G : E | s ≤ |⟪G, b⟫|} = (fun G : E => ⟪G, b⟫) ⁻¹' {x : ℝ | s ≤ |x|} := rfl
  have hmeas : MeasurableSet {x : ℝ | s ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hm : Measurable fun G : E => ⟪G, b⟫ := measurable_id.inner measurable_const
  rw [hset, ← Measure.map_apply hm hmeas, map_inner_std]
  by_cases hu0 : ‖b‖ = 0
  · rw [hu0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
      gaussianReal_zero_var]
    have hnot : (0 : ℝ) ∉ {x : ℝ | s ≤ |x|} := by
      show ¬ s ≤ |(0 : ℝ)|
      rw [abs_zero]
      exact not_le.2 hs
    have h0 : (Measure.dirac (0 : ℝ)) {x : ℝ | s ≤ |x|} = 0 := by
      rw [Measure.dirac_apply' _ hmeas]
      exact Set.indicator_of_notMem hnot _
    rw [h0]
    exact bot_le
  · have hupos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hu0)
    have hv : ((Real.toNNReal (‖b‖ ^ 2) : ℝ≥0) : ℝ) = ‖b‖ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
    refine (gaussianReal_abs_ge_le _ hs.le).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hv]
    have h1 : ‖b‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg b) hb 2
    have h2 : s ^ 2 / (2 * B ^ 2) ≤ s ^ 2 / (2 * ‖b‖ ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) (by linarith)
    have h3 : -s ^ 2 / (2 * ‖b‖ ^ 2) ≤ -s ^ 2 / (2 * B ^ 2) := by
      rw [neg_div, neg_div]
      linarith
    have h4 := Real.exp_le_exp.2 h3
    linarith

end Tail

variable {n : ℕ}

/-! ## The angular function as a linear functional of the coefficients -/

/-- The vector `w` with `F^Ξ_{i,p}(u) = ⟨Ξ, w⟩`. -/
noncomputable def angVec (i : Lvl n) (p : Deg n) (u : Lvl n → Point n) : Coef n :=
  WithLp.toLp 2 (fun k : CIdx n =>
    if k.1 = (i, p) then Real.sqrt n * aa n k.1.1 k.1.2 * tensorPow k.1.1 k.1.2.1 u k.2 else 0)

lemma blockProj_angVec_self (i : Lvl n) (p : Deg n) (u : Lvl n → Point n) :
    blockProj i p (angVec i p u) =
      (Real.sqrt n * aa n i p) • pureT (fun m c => u (sl i p m) c) := by
  ext ι
  have h1 : pureT (fun m c => u (sl i p m) c) ι = tensorPow i p.1 u ι := by
    rw [pureT_apply, tensorPow_eq_prod]
  rw [blockProj_apply, PiLp.smul_apply, smul_eq_mul, h1]
  show (if ((i, p) : Lvl n × Deg n) = (i, p) then _ else _) = _
  rw [if_pos rfl]

lemma blockProj_angVec_ne {i : Lvl n} {p : Deg n} {b : Lvl n × Deg n} (h : b ≠ (i, p))
    (u : Lvl n → Point n) : blockProj b.1 b.2 (angVec i p u) = 0 := by
  ext ι
  rw [blockProj_apply]
  show (if ((b.1, b.2) : Lvl n × Deg n) = (i, p) then _ else _) = _
  rw [if_neg (fun e => h e)]
  rfl

lemma inner_angVec (Ξ : Coef n) (i : Lvl n) (p : Deg n) (u : Lvl n → Point n) :
    ⟪Ξ, angVec i p u⟫ = angF Ξ i p u := by
  rw [inner_eq_sum_blocks, Finset.sum_eq_single (i, p)
    (fun b _ hb => by rw [blockProj_angVec_ne hb, inner_zero_right])
    (fun h => absurd (Finset.mem_univ _) h)]
  show ⟪blockProj i p Ξ, blockProj i p (angVec i p u)⟫ = _
  rw [blockProj_angVec_self, real_inner_smul_right, inner_ten, angF_eq]
  rfl

lemma aa_pos' (n : ℕ) (i : Lvl n) (p : Deg n) : 0 < aa n i p := by
  have hQ := QQ_two_le n
  have h1 : 0 < 1 / (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) := by
    have h2 : (0 : ℝ) < (QQ n : ℝ) := by linarith
    positivity
  exact lt_of_lt_of_le h1 (aa_ge n i p)

lemma norm_angVec_le (i : Lvl n) (p : Deg n) {u : Lvl n → Point n}
    (hu : ∀ j, i ≤ j → ‖u j‖ ≤ 1) : ‖angVec i p u‖ ≤ Real.sqrt n * aa n i p := by
  have ha := aa_pos' n i p
  have h1 : ‖angVec i p u‖ ^ 2 = ‖blockProj i p (angVec i p u)‖ ^ 2 := by
    rw [norm_sq_eq_sum_blocks]
    refine Finset.sum_eq_single (i, p) (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)
    rw [blockProj_angVec_ne hb, norm_zero]
    simp
  have h2 : ‖blockProj i p (angVec i p u)‖ ≤ Real.sqrt n * aa n i p := by
    rw [blockProj_angVec_self, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) ha.le)]
    refine mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) ha.le)
      (norm_pureT_le_one fun m => ?_)
    rw [← inner_eq_sum, real_inner_self_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (hu _ (le_sl i p m))
  have h3 : ‖angVec i p u‖ ^ 2 ≤ (Real.sqrt n * aa n i p) ^ 2 := by
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  exact le_of_sq_le_sq h3 (mul_nonneg (Real.sqrt_nonneg _) ha.le)

/-! ## One pair `(i, p)` -/

/-- The threshold of the admissible event (21). -/
noncomputable def thr (c : Consts) (n : ℕ) (i : Lvl n) (p : Deg n) : ℝ :=
  c.Cf * n * aa n i p *
    Real.sqrt (((hh n - i + 1 : ℕ) : ℝ) * Real.log (2 * (PP n : ℝ) * S n i))

lemma seven_le_PP (n : ℕ) : (7 : ℝ) ≤ (PP n : ℝ) := by
  have hQ := QQ_two_le n
  rw [PP_cast]
  calc (7 : ℝ) ≤ 2 ^ 64 := by norm_num
    _ ≤ (QQ n : ℝ) ^ 64 := pow_le_pow_left₀ (by norm_num) hQ 64

lemma expo_aux {Cf nn a X Y bl : ℝ} (hX : X ^ 2 = nn) (hY : Y ^ 2 = bl) (hXa : X * a ≠ 0) :
    -(Cf * nn * a * Y / 2) ^ 2 / (2 * (X * a) ^ 2) = -(Cf ^ 2 * nn * bl / 8) := by
  have hden : (2 * (X * a) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hXa)
  have h1 : (Cf * nn * a * Y / 2) ^ 2 = Cf ^ 2 * nn * bl / 8 * (2 * (X * a) ^ 2) := by
    calc (Cf * nn * a * Y / 2) ^ 2 = Cf ^ 2 * nn ^ 2 * a ^ 2 * Y ^ 2 / 4 := by ring
      _ = Cf ^ 2 * nn * bl / 8 * (2 * (X * a) ^ 2) := by
          rw [hY, mul_pow X, hX]
          ring
  rw [h1, neg_div, mul_div_assoc, div_self hden, mul_one]

lemma base_aux {E0 q r : ℝ} (hE : E0 ≤ 12) (hq0 : 0 ≤ q) (hqr : q ≤ r)
    (hr : 7 ≤ r) : 1 + 2 * (E0 * q) ≤ (2 * r) ^ 2 := by
  have h1 : E0 * q ≤ 12 * r := mul_le_mul hE hqr hq0 (by norm_num)
  have h2 : 7 * r ≤ r * r := mul_le_mul_of_nonneg_right hr (by linarith)
  have h3 : (2 * r) ^ 2 = 4 * (r * r) := by ring
  rw [h3]
  linarith

lemma final_aux {Cf nn bl K : ℝ} (hCf : 5 ≤ Cf) (hn : 0 ≤ nn) (hbl : 1 ≤ bl)
    (hK : K = Cf ^ 2 * nn * bl / 8) : 2 * nn * bl - K ≤ -nn := by
  have h25 : (25 : ℝ) ≤ Cf ^ 2 := by
    have h := mul_le_mul hCf hCf (by norm_num) (by linarith : (0 : ℝ) ≤ Cf)
    rw [sq]
    linarith
  have ht0 : 0 ≤ nn * bl := mul_nonneg hn (by linarith)
  have h1 : 25 * (nn * bl) ≤ Cf ^ 2 * (nn * bl) := mul_le_mul_of_nonneg_right h25 ht0
  have ht : nn ≤ nn * bl := le_mul_of_one_le_right hn hbl
  rw [hK]
  linarith

lemma term_bound (c : Consts) (hCf : 5 ≤ c.Cf) (hn : 1 ≤ n) (i : Lvl n) (p : Deg n)
    (Nn : Finset (Lvl n → Point n))
    (hcard : (Nn.card : ℝ) ≤
      ((1 + 2 * (Real.exp 1 * Real.pi * ((p.1 : ℝ) * S n i))) ^ n) ^ (hh n - i + 1))
    (hunit : ∀ u' ∈ Nn, ∀ j, i ≤ j → ‖u' j‖ = 1) :
    mu n (Set.iUnion fun u' => Set.iUnion fun (_ : u' ∈ Nn) =>
        {Ξ : Coef n | thr c n i p / 2 ≤ |⟪Ξ, angVec i p u'⟫|}) ≤
      ENNReal.ofReal (2 * Real.exp (-(n : ℝ))) := by
  have ha := aa_pos' n i p
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP7 := seven_le_PP n
  have hS1 : (1 : ℝ) ≤ (S n i : ℝ) := by exact_mod_cast S_pos n i
  have hpP : (p.1 : ℝ) ≤ (PP n : ℝ) := by exact_mod_cast (deg_bounds p).2
  have hp0 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = hh n - i + 1 := ⟨_, rfl⟩
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by
    have h : 1 ≤ b := by omega
    exact_mod_cast h
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 * (PP n : ℝ) * S n i := ⟨_, rfl⟩
  have hR14 : 14 ≤ R := by
    have h1 : (7 : ℝ) * 1 ≤ (PP n : ℝ) * S n i := mul_le_mul hP7 hS1 (by norm_num) (by linarith)
    rw [hR]
    linarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log R := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le (by linarith)]
    have h := Real.exp_one_lt_d9
    linarith
  have hexpl : Real.exp l = R := by
    rw [hl]
    exact Real.exp_log (by linarith)
  have hbl : 1 ≤ (b : ℝ) * l := by
    have h1 : (1 : ℝ) * 1 ≤ (b : ℝ) * l := mul_le_mul hb1 hl1 (by norm_num) (by linarith)
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.sqrt n := ⟨_, rfl⟩
  have hX2 : X ^ 2 = n := by
    rw [hX]
    exact Real.sq_sqrt hn0.le
  have hXpos : 0 < X := by
    rw [hX]
    exact Real.sqrt_pos.2 hn0
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = Real.sqrt ((b : ℝ) * l) := ⟨_, rfl⟩
  have hY2 : Y ^ 2 = (b : ℝ) * l := by
    rw [hY]
    exact Real.sq_sqrt (by linarith)
  have hYpos : 0 < Y := by
    rw [hY]
    exact Real.sqrt_pos.2 (by linarith)
  have hthr : thr c n i p = c.Cf * n * aa n i p * Y := by
    unfold thr
    rw [hY, hl, hR, hb]
  have hCf0 : 0 < c.Cf := by linarith
  have hthr0 : 0 < thr c n i p / 2 := by
    rw [hthr]
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = c.Cf ^ 2 * n * ((b : ℝ) * l) / 8 := ⟨_, rfl⟩
  -- the tail at one net point
  have hexpo : -(thr c n i p / 2) ^ 2 / (2 * (X * aa n i p) ^ 2) = -K := by
    rw [hthr, hK]
    exact expo_aux hX2 hY2 (mul_ne_zero hXpos.ne' ha.ne')
  have htail : ∀ u' ∈ Nn, mu n {Ξ : Coef n | thr c n i p / 2 ≤ |⟪Ξ, angVec i p u'⟫|} ≤
      ENNReal.ofReal (2 * Real.exp (-K)) := by
    intro u' hu'
    have h1 := std_abs_inner_ge_le (E := Coef n) (angVec i p u') (B := X * aa n i p)
      (by
        rw [hX]
        exact norm_angVec_le i p fun j hj => (hunit u' hu' j hj).le) hthr0
    rw [hexpo] at h1
    exact h1
  -- the number of net points
  have hbase : 1 + 2 * (Real.exp 1 * Real.pi * ((p.1 : ℝ) * S n i)) ≤ R ^ 2 := by
    have he : Real.exp 1 ≤ 3 := by
      have h := Real.exp_one_lt_d9
      linarith
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have hpi0 := Real.pi_pos
    have he0 := Real.exp_pos 1
    have h1 : Real.exp 1 * Real.pi ≤ 12 := by
      have h2 : Real.exp 1 * Real.pi ≤ 3 * 4 := mul_le_mul he hpi hpi0.le (by norm_num)
      linarith
    have hpS : (p.1 : ℝ) * S n i ≤ (PP n : ℝ) * S n i :=
      mul_le_mul_of_nonneg_right hpP (by linarith)
    have hPS : (7 : ℝ) ≤ (PP n : ℝ) * S n i := by
      have h3 : (7 : ℝ) * 1 ≤ (PP n : ℝ) * S n i := mul_le_mul hP7 hS1 (by norm_num) (by linarith)
      linarith
    have h4 := base_aux h1 (mul_nonneg hp0 (by linarith)) hpS hPS
    have h5 : R = 2 * ((PP n : ℝ) * S n i) := by
      rw [hR]
      ring
    rw [h5]
    exact h4
  have hcard' : (Nn.card : ℝ) ≤ Real.exp (2 * n * ((b : ℝ) * l)) := by
    have hbase0 : 0 ≤ 1 + 2 * (Real.exp 1 * Real.pi * ((p.1 : ℝ) * S n i)) := by
      have h3 := Real.exp_pos 1
      have h4 := Real.pi_pos
      have h5 : 0 ≤ Real.exp 1 * Real.pi * ((p.1 : ℝ) * S n i) :=
        mul_nonneg (mul_nonneg h3.le h4.le) (mul_nonneg hp0 (by linarith))
      linarith
    have h1 : (Nn.card : ℝ) ≤ ((R ^ 2) ^ n) ^ b := by
      rw [← hb] at hcard
      exact hcard.trans (pow_le_pow_left₀ (pow_nonneg hbase0 n)
        (pow_le_pow_left₀ hbase0 hbase n) b)
    have h2 : ((R ^ 2) ^ n) ^ b = Real.exp (2 * n * ((b : ℝ) * l)) := by
      rw [← hexpl, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [← h2]
    exact h1
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum htail).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
    (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hK1 : 2 * n * ((b : ℝ) * l) - K ≤ -(n : ℝ) := final_aux hCf hn0.le hbl hK
  have hexp0 : 0 ≤ 2 * Real.exp (-K) := mul_nonneg zero_le_two (Real.exp_pos _).le
  calc (Nn.card : ℝ) * (2 * Real.exp (-K))
      ≤ Real.exp (2 * n * ((b : ℝ) * l)) * (2 * Real.exp (-K)) :=
        mul_le_mul_of_nonneg_right hcard' hexp0
    _ = 2 * Real.exp (2 * n * ((b : ℝ) * l) - K) := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring
    _ ≤ 2 * Real.exp (-(n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hK1) (by norm_num)

/-! ## Proposition 4.2 (1) -/

/-- **Proposition 4.2 (1).** `µ_n(E_n^c) ≤ 2 (h+1) P e^{-n}` for `C_f ≥ 5` and `n ≥ 1`. -/
theorem measure_Eadm_compl_le (c : Consts) (hCf : 5 ≤ c.Cf) {n : ℕ} (hn : 1 ≤ n) :
    mu n (Eadm c n)ᶜ ≤
      ENNReal.ofReal (2 * ((hh n : ℝ) + 1) * PP n * Real.exp (-(n : ℝ))) := by
  classical
  choose Nn hNcard hNunit hNsup using fun b : Lvl n × Deg n => exists_sup_net hn b.1 b.2
  have hsub : (Eadm c n)ᶜ ⊆ Set.iUnion fun b : Lvl n × Deg n =>
      Set.iUnion fun u' => Set.iUnion fun (_ : u' ∈ Nn b) =>
      {Ξ : Coef n | thr c n b.1 b.2 / 2 ≤ |⟪Ξ, angVec b.1 b.2 u'⟫|} := by
    intro Ξ hΞ
    by_contra hcon
    apply hΞ
    show ∀ (i : Lvl n) (p : Deg n) (u : Lvl n → Point n), (∀ j, i ≤ j → ‖u j‖ = 1) →
      |angF Ξ i p u| ≤ thr c n i p
    intro i p u hu
    have hall : ∀ u' ∈ Nn (i, p), |angF Ξ i p u'| ≤ thr c n i p / 2 := by
      intro u' hu'
      by_contra h
      apply hcon
      rw [Set.mem_iUnion]
      refine ⟨(i, p), ?_⟩
      rw [Set.mem_iUnion₂]
      refine ⟨u', hu', ?_⟩
      show thr c n i p / 2 ≤ |⟪Ξ, angVec i p u'⟫|
      rw [inner_angVec]
      exact (not_le.1 h).le
    have h1 := hNsup (i, p) Ξ (thr c n i p / 2) hall u hu
    linarith
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have hterm : ∀ b : Lvl n × Deg n,
      mu n (Set.iUnion fun u' => Set.iUnion fun (_ : u' ∈ Nn b) =>
        {Ξ : Coef n | thr c n b.1 b.2 / 2 ≤ |⟪Ξ, angVec b.1 b.2 u'⟫|}) ≤
        ENNReal.ofReal (2 * Real.exp (-(n : ℝ))) := fun b =>
    term_bound c hCf hn b.1 b.2 (Nn b) (hNcard b) (hNunit b)
  refine (Finset.sum_le_sum fun b _ => hterm b).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcardD : (Fintype.card (Deg n) : ℝ) ≤ (PP n : ℝ) := by
    rw [Fintype.card_coe]
    have hsub' : degs n ⊆ Finset.Icc 1 (PP n) := by
      intro q hq
      unfold degs at hq
      rw [Finset.mem_filter, Finset.mem_range] at hq
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have h := Finset.card_le_card hsub'
    rw [Nat.card_Icc] at h
    have h' : (degs n).card ≤ PP n := by omega
    exact_mod_cast h'
  have he : 0 ≤ Real.exp (-(n : ℝ)) := (Real.exp_pos _).le
  push_cast
  calc ((hh n : ℝ) + 1) * (Fintype.card (Deg n) : ℝ) * (2 * Real.exp (-(n : ℝ)))
      ≤ ((hh n : ℝ) + 1) * (PP n : ℝ) * (2 * Real.exp (-(n : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcardD (by positivity))
          (by positivity)
    _ = 2 * ((hh n : ℝ) + 1) * PP n * Real.exp (-(n : ℝ)) := by ring

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Prop42.Curve ====================

section

/-!
# Second derivatives along curves, and the scaled rotations

Zhou, Suzuki, arXiv:2611.05813, proof of Proposition 4.2 (2) (pp. 28–29). The source bounds the
Hessians of the fields, gates and loads through the velocity and the covariant acceleration of the
curves `t ↦ x_j(t)/‖x_j(t)‖` on the spheres.

Here the Hessian quadratic form at `x` in a direction `v` is computed along a curve `γ` with
`γ(0) = x`, `γ'(0) = v`: for a `C²` function `W`,
`(W ∘ γ)''(0) = ⟨v, D(grad W)(x) v⟩ + ⟨grad W(x), γ''(0)⟩`.
The curve is chosen blockwise: a block with `‖x_j‖ ≥ 0.6 √n` moves by
`γ_j(t) = (R_j + α_j t)(cos(ω_j t) u_j + sin(ω_j t) w_j)`, with `u_j = x_j/R_j`,
`α_j = ⟨u_j, v_j⟩`, `w_j` the direction of the tangential part of `v_j` and `ω_j` its length
divided by `R_j`; the other blocks move on the line `x_j + t v_j`. Along `γ` the radius of a large
block is an affine function of `t` and its direction rotates uniformly, and
`‖γ''(0)‖ ≤ 4 ‖v‖² / √n`.
-/

open scoped RealInnerProductSpace ContDiff

namespace SampQueryLB.Dev.Prop42

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor OAI.LogConcaveSampling

/-- A smooth map is of class `C²`. -/
lemma contDiff_two_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ 2 f := by
  have h2 := contDiff_infty.1 h 2
  exact_mod_cast h2

/-! ## The second derivative of a function along a curve -/

section Chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma inner_gradient_eq (f : E → ℝ) (x v : E) : ⟪gradient f x, v⟫ = fderiv ℝ f x v := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

lemma isBoundedLinearMap_toDual_symm :
    IsBoundedLinearMap ℝ fun L : E →L[ℝ] ℝ => (InnerProductSpace.toDual ℝ E).symm L where
  map_add a b := map_add _ a b
  map_smul c a := by simp
  bound := ⟨1, one_pos, fun a => by simp⟩

lemma differentiable_gradient {W : E → ℝ} (hW : ContDiff ℝ 2 W) :
    Differentiable ℝ (gradient W) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ W) := hW.fderiv_right (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ W) := h1.differentiable (by norm_num)
  have h3 := (isBoundedLinearMap_toDual_symm (E := E)).differentiable.comp h2
  exact h3

/-- For `W` and `γ` of class `C²`: `(W ∘ γ)'(0) = ⟨grad W, γ'⟩` and
`(W ∘ γ)''(0) = ⟨γ', D(grad W) γ'⟩ + ⟨grad W, γ''⟩`, at `t = 0`. -/
theorem curve_second_deriv {W : E → ℝ} (hW : ContDiff ℝ 2 W) {γ : ℝ → E}
    (hγ : ContDiff ℝ 2 γ) :
    deriv (fun s => W (γ s)) 0 = ⟪gradient W (γ 0), deriv γ 0⟫ ∧
      deriv (deriv fun s => W (γ s)) 0 =
        ⟪deriv γ 0, fderiv ℝ (gradient W) (γ 0) (deriv γ 0)⟫ +
          ⟪gradient W (γ 0), deriv (deriv γ) 0⟫ := by
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hγd : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hG := differentiable_gradient hW
  have h1 : ∀ t, HasDerivAt (fun s => W (γ s)) ⟪gradient W (γ t), deriv γ t⟫ t := by
    intro t
    have h := (hWd (γ t)).hasFDerivAt.comp_hasDerivAt t (hγd t).hasDerivAt
    rw [inner_gradient_eq]
    exact h
  have hfun : deriv (fun s => W (γ s)) = fun t => ⟪gradient W (γ t), deriv γ t⟫ :=
    funext fun t => (h1 t).deriv
  refine ⟨(h1 0).deriv, ?_⟩
  rw [hfun]
  have hGγ : HasDerivAt (fun t => gradient W (γ t))
      (fderiv ℝ (gradient W) (γ 0) (deriv γ 0)) 0 :=
    (hG (γ 0)).hasFDerivAt.comp_hasDerivAt 0 (hγd 0).hasDerivAt
  have hγ' : HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 :=
    (hγ.differentiable_deriv_two 0).hasDerivAt
  have h2 := hGγ.inner ℝ hγ'
  rw [h2.deriv, real_inner_comm (deriv γ 0)]
  ring

end Chain

variable {n : ℕ}

/-! ## Points and blocks -/

/-- Assemble a point from its blocks. -/
noncomputable def unblk : (Lvl n → Point n) →L[ℝ] Point (dn n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 fun idx : Fin (dn n) =>
        w ((finProdFinEquiv (m := hh n + 1) (n := n)).symm idx).1
          ((finProdFinEquiv (m := hh n + 1) (n := n)).symm idx).2
      map_add' := fun u v => by
        ext idx
        rfl
      map_smul' := fun r u => by
        ext idx
        rfl }

lemma blk_unblk (w : Lvl n → Point n) (l : Lvl n) : blk (unblk w) l = w l := by
  ext a
  rw [blk_apply]
  show w ((finProdFinEquiv (m := hh n + 1) (n := n)).symm (finProdFinEquiv (l, a))).1
    ((finProdFinEquiv (m := hh n + 1) (n := n)).symm (finProdFinEquiv (l, a))).2 = w l a
  rw [Equiv.symm_apply_apply]

lemma unblk_blk (x : Point (dn n)) : unblk (fun j => blk x j) = x := by
  ext idx
  have h3 : (finProdFinEquiv (m := hh n + 1) (n := n))
      ((finProdFinEquiv (m := hh n + 1) (n := n)).symm idx) = idx :=
    Equiv.apply_symm_apply _ idx
  exact congrArg (fun k : Fin ((hh n + 1) * n) => x k) h3

lemma norm_sq_eq_sum_blk (x : Point (dn n)) : ‖x‖ ^ 2 = ∑ j : Lvl n, ‖blk x j‖ ^ 2 := by
  rw [norm_sq_eq_sum]
  have h1 : ∑ k : Fin (dn n), x k * x k =
      ∑ q : Lvl n × Fin n, x (finProdFinEquiv q) * x (finProdFinEquiv q) :=
    (Equiv.sum_comp finProdFinEquiv (fun k : Fin ((hh n + 1) * n) => x k * x k)).symm
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_sq_eq_sum]
  rfl

/-! ## Scaled rotations of a vector -/

section Rot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma hasDerivAt_cos_mul (om t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (om * s)) (-(om * Real.sin (om * t))) t := by
  have h := ((hasDerivAt_id' t).const_mul om).cos
  exact h.congr_deriv (by ring)

lemma hasDerivAt_sin_mul (om t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin (om * s)) (om * Real.cos (om * t)) t := by
  have h := ((hasDerivAt_id' t).const_mul om).sin
  exact h.congr_deriv (by ring)

lemma hasDerivAt_affine (R α t : ℝ) : HasDerivAt (fun s : ℝ => R + α * s) α t := by
  have h := ((hasDerivAt_id' t).const_mul α).const_add R
  exact h.congr_deriv (mul_one α)

lemma hasDerivAt_rot (e f : F) (om t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (om * s) • e + Real.sin (om * s) • f)
      ((-(om * Real.sin (om * t))) • e + (om * Real.cos (om * t)) • f) t :=
  ((hasDerivAt_cos_mul om t).smul_const e).add ((hasDerivAt_sin_mul om t).smul_const f)

lemma hasDerivAt_rot1 (e f : F) (om t : ℝ) :
    HasDerivAt (fun s : ℝ => (-(om * Real.sin (om * s))) • e + (om * Real.cos (om * s)) • f)
      ((-(om * (om * Real.cos (om * t)))) • e + (om * (-(om * Real.sin (om * t)))) • f) t :=
  ((((hasDerivAt_sin_mul om t).const_mul om).neg).smul_const e).add
    (((hasDerivAt_cos_mul om t).const_mul om).smul_const f)

lemma hasDerivAt_srot (e f : F) (R α om t : ℝ) :
    HasDerivAt (fun s : ℝ => (R + α * s) • (Real.cos (om * s) • e + Real.sin (om * s) • f))
      ((R + α * t) • ((-(om * Real.sin (om * t))) • e + (om * Real.cos (om * t)) • f) +
        α • (Real.cos (om * t) • e + Real.sin (om * t) • f)) t :=
  (hasDerivAt_affine R α t).smul (hasDerivAt_rot e f om t)

lemma hasDerivAt_srot1 (e f : F) (R α om t : ℝ) :
    HasDerivAt (fun s : ℝ => (R + α * s) • ((-(om * Real.sin (om * s))) • e +
          (om * Real.cos (om * s)) • f) + α • (Real.cos (om * s) • e + Real.sin (om * s) • f))
      (((R + α * t) • ((-(om * (om * Real.cos (om * t)))) • e +
            (om * (-(om * Real.sin (om * t)))) • f) +
          α • ((-(om * Real.sin (om * t))) • e + (om * Real.cos (om * t)) • f)) +
        α • ((-(om * Real.sin (om * t))) • e + (om * Real.cos (om * t)) • f)) t :=
  ((hasDerivAt_affine R α t).smul (hasDerivAt_rot1 e f om t)).add
    ((hasDerivAt_rot e f om t).const_smul α)

lemma srot_deriv_zero (e f : F) (R α om : ℝ) :
    deriv (fun s : ℝ => (R + α * s) • (Real.cos (om * s) • e + Real.sin (om * s) • f)) 0 =
      α • e + (R * om) • f := by
  rw [(hasDerivAt_srot e f R α om 0).deriv]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, neg_zero, zero_smul, add_zero,
    zero_add, one_smul]
  rw [smul_smul, add_comm]

lemma srot_deriv2_zero (e f : F) (R α om : ℝ) :
    deriv (deriv fun s : ℝ => (R + α * s) • (Real.cos (om * s) • e + Real.sin (om * s) • f)) 0 =
      (2 * α * om) • f - (R * om ^ 2) • e := by
  have hfun : deriv (fun s : ℝ => (R + α * s) • (Real.cos (om * s) • e + Real.sin (om * s) • f)) =
      fun s : ℝ => (R + α * s) • ((-(om * Real.sin (om * s))) • e +
          (om * Real.cos (om * s)) • f) + α • (Real.cos (om * s) • e + Real.sin (om * s) • f) :=
    funext fun t => (hasDerivAt_srot e f R α om t).deriv
  rw [hfun, (hasDerivAt_srot1 e f R α om 0).deriv]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, neg_zero, zero_smul, add_zero,
    zero_add]
  rw [smul_smul, smul_smul, add_assoc, ← add_smul, sub_eq_add_neg, ← neg_smul, add_comm]
  congr 2 <;> ring

end Rot

/-! ## The curve -/

/-- `α_j = ⟨u_j, v_j⟩`, the radial speed of block `j`. -/
noncomputable def cA (x v : Point (dn n)) (j : Lvl n) : ℝ := ⟪dir x j, blk v j⟫

/-- The tangential part of `v_j`. -/
noncomputable def cW (x v : Point (dn n)) (j : Lvl n) : Point n :=
  blk v j - cA x v j • dir x j

/-- The direction of the tangential part of `v_j` (`0` if it vanishes). -/
noncomputable def cWh (x v : Point (dn n)) (j : Lvl n) : Point n := ‖cW x v j‖⁻¹ • cW x v j

/-- `ω_j`, the angular speed of block `j`. -/
noncomputable def cOm (x v : Point (dn n)) (j : Lvl n) : ℝ := ‖cW x v j‖ / ‖blk x j‖

lemma inner_dir_cW {x : Point (dn n)} {j : Lvl n} (hx : blk x j ≠ 0) (v : Point (dn n)) :
    ⟪dir x j, cW x v j⟫ = 0 := by
  unfold cW cA
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_dir hx]
  ring

lemma norm_cWh_le (x v : Point (dn n)) (j : Lvl n) : ‖cWh x v j‖ ≤ 1 := by
  unfold cWh
  by_cases h : cW x v j = 0
  · rw [h, smul_zero, norm_zero]
    exact zero_le_one
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma norm_smul_cWh (x v : Point (dn n)) (j : Lvl n) : ‖cW x v j‖ • cWh x v j = cW x v j := by
  unfold cWh
  by_cases h : cW x v j = 0
  · rw [h, smul_zero, smul_zero]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

lemma blk_v_eq (x v : Point (dn n)) (j : Lvl n) : blk v j = cA x v j • dir x j + cW x v j := by
  unfold cW
  abel

lemma norm_blk_v_sq {x : Point (dn n)} {j : Lvl n} (hx : blk x j ≠ 0) (v : Point (dn n)) :
    ‖blk v j‖ ^ 2 = cA x v j ^ 2 + ‖cW x v j‖ ^ 2 := by
  have h : ‖cA x v j • dir x j + cW x v j‖ ^ 2 = cA x v j ^ 2 + ‖cW x v j‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_left, inner_dir_cW hx, norm_dir hx,
      Real.norm_eq_abs, mul_one, mul_zero, mul_zero, add_zero, sq_abs]
  rw [← blk_v_eq] at h
  exact h

/-- The rotating direction of block `j`. -/
noncomputable def cRho (x v : Point (dn n)) (j : Lvl n) (t : ℝ) : Point n :=
  Real.cos (cOm x v j * t) • dir x j + Real.sin (cOm x v j * t) • cWh x v j

lemma norm_cRho {x : Point (dn n)} {j : Lvl n} (hx : blk x j ≠ 0) (v : Point (dn n)) (t : ℝ) :
    ‖cRho x v j t‖ = 1 := by
  unfold cRho
  by_cases h : cW x v j = 0
  · have hω : cOm x v j = 0 := by
      unfold cOm
      rw [h, norm_zero, zero_div]
    have hwh : cWh x v j = 0 := by
      unfold cWh
      rw [h, smul_zero]
    rw [hω, hwh, zero_mul, Real.cos_zero, one_smul, smul_zero, add_zero]
    exact norm_dir hx
  · have hwh : ‖cWh x v j‖ = 1 := by
      unfold cWh
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
    refine norm_cos_sin (norm_dir hx) hwh ?_ _
    unfold cWh
    rw [real_inner_smul_right, inner_dir_cW hx, mul_zero]

/-- The curve in block `j`. -/
noncomputable def gamJ (x v : Point (dn n)) (j : Lvl n) (t : ℝ) : Point n :=
  if 0.6 * Real.sqrt n ≤ ‖blk x j‖ then (‖blk x j‖ + cA x v j * t) • cRho x v j t
  else blk x j + t • blk v j

/-- The second derivative of the curve in block `j` at `t = 0`. -/
noncomputable def accJ (x v : Point (dn n)) (j : Lvl n) : Point n :=
  if 0.6 * Real.sqrt n ≤ ‖blk x j‖ then
    (2 * cA x v j * cOm x v j) • cWh x v j - (‖blk x j‖ * cOm x v j ^ 2) • dir x j
  else 0

lemma gamJ_big {x : Point (dn n)} {j : Lvl n} (h : 0.6 * Real.sqrt n ≤ ‖blk x j‖)
    (v : Point (dn n)) :
    gamJ x v j = fun t : ℝ => (‖blk x j‖ + cA x v j * t) •
      (Real.cos (cOm x v j * t) • dir x j + Real.sin (cOm x v j * t) • cWh x v j) := by
  funext t
  unfold gamJ cRho
  rw [if_pos h]

lemma gamJ_small {x : Point (dn n)} {j : Lvl n} (h : ¬ 0.6 * Real.sqrt n ≤ ‖blk x j‖)
    (v : Point (dn n)) : gamJ x v j = fun t : ℝ => blk x j + t • blk v j := by
  funext t
  unfold gamJ
  rw [if_neg h]

lemma contDiff_gamJ (x v : Point (dn n)) (j : Lvl n) : ContDiff ℝ ∞ (gamJ x v j) := by
  by_cases h : 0.6 * Real.sqrt n ≤ ‖blk x j‖
  · rw [gamJ_big h]
    fun_prop
  · rw [gamJ_small h]
    fun_prop

lemma norm_smul_dir (x : Point (dn n)) (j : Lvl n) : ‖blk x j‖ • dir x j = blk x j := by
  unfold dir
  by_cases h0 : blk x j = 0
  · rw [h0, smul_zero, smul_zero]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]

lemma gamJ_zero (x v : Point (dn n)) (j : Lvl n) : gamJ x v j 0 = blk x j := by
  by_cases h : 0.6 * Real.sqrt n ≤ ‖blk x j‖
  · rw [gamJ_big h]
    simp only [mul_zero, add_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul]
    exact norm_smul_dir x j
  · rw [gamJ_small h]
    simp

lemma big_pos (hn : 1 ≤ n) {x : Point (dn n)} {j : Lvl n}
    (h : 0.6 * Real.sqrt n ≤ ‖blk x j‖) : 0 < ‖blk x j‖ := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  linarith

lemma deriv_line (a b : Point n) (t : ℝ) : deriv (fun s : ℝ => a + s • b) t = b := by
  have h := ((hasDerivAt_id' t).smul_const b).const_add a
  rw [h.deriv, one_smul]

lemma deriv_gamJ_zero (hn : 1 ≤ n) (x v : Point (dn n)) (j : Lvl n) :
    deriv (gamJ x v j) 0 = blk v j := by
  by_cases h : 0.6 * Real.sqrt n ≤ ‖blk x j‖
  · have hR := big_pos hn h
    have e : ‖blk x j‖ * cOm x v j = ‖cW x v j‖ := by
      unfold cOm
      rw [mul_div_cancel₀ _ hR.ne']
    rw [gamJ_big h, srot_deriv_zero, e, norm_smul_cWh]
    exact (blk_v_eq x v j).symm
  · rw [gamJ_small h, deriv_line]

lemma deriv2_gamJ_zero (x v : Point (dn n)) (j : Lvl n) :
    deriv (deriv (gamJ x v j)) 0 = accJ x v j := by
  by_cases h : 0.6 * Real.sqrt n ≤ ‖blk x j‖
  · rw [gamJ_big h, srot_deriv2_zero]
    unfold accJ
    rw [if_pos h]
  · have hd : deriv (fun s : ℝ => blk x j + s • blk v j) = fun _ => blk v j :=
      funext fun t => deriv_line _ _ t
    rw [gamJ_small h, hd]
    unfold accJ
    rw [if_neg h]
    simp

/-- The curve `γ_{x,v}`. -/
noncomputable def gam (x v : Point (dn n)) (t : ℝ) : Point (dn n) :=
  unblk fun j => gamJ x v j t

/-- `γ''(0)`. -/
noncomputable def acc (x v : Point (dn n)) : Point (dn n) := unblk fun j => accJ x v j

lemma blk_gam (x v : Point (dn n)) (t : ℝ) (j : Lvl n) : blk (gam x v t) j = gamJ x v j t :=
  blk_unblk _ j

lemma contDiff_gam (x v : Point (dn n)) : ContDiff ℝ ∞ (gam x v) := by
  have h := (unblk (n := n)).contDiff.comp (contDiff_pi.2 fun j => contDiff_gamJ x v j)
  exact h

lemma gam_zero (x v : Point (dn n)) : gam x v 0 = x := by
  unfold gam
  simp_rw [gamJ_zero]
  exact unblk_blk x

lemma hasDerivAt_gam (x v : Point (dn n)) (t : ℝ) :
    HasDerivAt (gam x v) (unblk fun j => deriv (gamJ x v j) t) t := by
  have h1 : HasDerivAt (fun s : ℝ => (fun j => gamJ x v j s : Lvl n → Point n))
      (fun j => deriv (gamJ x v j) t) t :=
    hasDerivAt_pi.2 fun j => ((contDiff_gamJ x v j).differentiable (by simp) t).hasDerivAt
  have h2 := (unblk (n := n)).hasFDerivAt.comp_hasDerivAt t h1
  exact h2

lemma deriv_gam_zero (hn : 1 ≤ n) (x v : Point (dn n)) : deriv (gam x v) 0 = v := by
  rw [(hasDerivAt_gam x v 0).deriv]
  simp_rw [deriv_gamJ_zero hn]
  exact unblk_blk v

lemma deriv2_gam_zero (x v : Point (dn n)) : deriv (deriv (gam x v)) 0 = acc x v := by
  have hfun : deriv (gam x v) = fun t => unblk fun j => deriv (gamJ x v j) t :=
    funext fun t => (hasDerivAt_gam x v t).deriv
  have h1 : HasDerivAt (fun s : ℝ => (fun j => deriv (gamJ x v j) s : Lvl n → Point n))
      (fun j => deriv (deriv (gamJ x v j)) 0) 0 :=
    hasDerivAt_pi.2 fun j =>
      ((contDiff_two_of_infty (contDiff_gamJ x v j)).differentiable_deriv_two 0).hasDerivAt
  have h2 := (unblk (n := n)).hasFDerivAt.comp_hasDerivAt 0 h1
  rw [hfun]
  have h3 : deriv (fun t => unblk fun j => deriv (gamJ x v j) t) 0 =
      unblk fun j => deriv (deriv (gamJ x v j)) 0 := h2.deriv
  rw [h3]
  unfold acc
  simp_rw [deriv2_gamJ_zero]

/-! ## The size of `γ''(0)` -/

lemma norm_accJ_le (hn : 1 ≤ n) (x v : Point (dn n)) (j : Lvl n) :
    ‖accJ x v j‖ ≤ 4 * ‖blk v j‖ ^ 2 / Real.sqrt n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  unfold accJ
  by_cases h : 0.6 * Real.sqrt n ≤ ‖blk x j‖
  · rw [if_pos h]
    have hR := big_pos hn h
    have hx0 : blk x j ≠ 0 := norm_pos_iff.1 hR
    obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = ‖blk x j‖ := ⟨_, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = cA x v j := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ‖cW x v j‖ := ⟨_, rfl⟩
    have hβ0 : 0 ≤ β := by
      rw [hβ]
      exact norm_nonneg _
    have hRpos : 0 < R := by
      rw [hRd]
      exact hR
    have hpyth : ‖blk v j‖ ^ 2 = α ^ 2 + β ^ 2 := by
      rw [hα, hβ]
      exact norm_blk_v_sq hx0 v
    have hω : cOm x v j = β / R := by
      unfold cOm
      rw [hβ, hRd]
    rw [← hRd, ← hα, hω]
    have h1 : ‖(2 * α * (β / R)) • cWh x v j - (R * (β / R) ^ 2) • dir x j‖ ≤
        |2 * α * (β / R)| * 1 + |R * (β / R) ^ 2| * 1 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_cWh_le x v j) (abs_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs, norm_dir hx0]
    have h2 : |2 * α * (β / R)| = 2 * |α| * β / R := by
      rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hβ0, abs_of_pos hRpos, abs_two]
      ring
    have h3 : |R * (β / R) ^ 2| = β ^ 2 / R := by
      rw [abs_of_nonneg (mul_nonneg hRpos.le (sq_nonneg _)), div_pow, sq R, ← mul_div_assoc,
        mul_div_mul_left _ _ hRpos.ne']
    rw [h2, h3, mul_one, mul_one] at h1
    have h4 : 2 * |α| * β ≤ α ^ 2 + β ^ 2 := by
      have h := sq_nonneg (|α| - β)
      have e : (|α| - β) ^ 2 = α ^ 2 - 2 * |α| * β + β ^ 2 := by rw [sub_sq, sq_abs]
      rw [e] at h
      linarith
    have h5 : 2 * |α| * β / R + β ^ 2 / R ≤ 2 * ‖blk v j‖ ^ 2 / R := by
      rw [← add_div, hpyth]
      refine div_le_div_of_nonneg_right ?_ hRpos.le
      linarith [sq_nonneg α, sq_nonneg β]
    have h6 : 2 * ‖blk v j‖ ^ 2 / R ≤ 4 * ‖blk v j‖ ^ 2 / Real.sqrt n := by
      rw [div_le_div_iff₀ hRpos hs]
      have hRn : 0.6 * Real.sqrt n ≤ R := by
        rw [hRd]
        exact h
      have h7 : 0 ≤ ‖blk v j‖ ^ 2 := sq_nonneg _
      have h8 := mul_le_mul_of_nonneg_left hRn h7
      have h9 := mul_nonneg h7 hs.le
      linarith
    exact h1.trans (h5.trans h6)
  · rw [if_neg h, norm_zero]
    positivity

/-- `‖γ''(0)‖ ≤ 4 ‖v‖² / √n`. -/
theorem norm_acc_le (hn : 1 ≤ n) (x v : Point (dn n)) :
    ‖acc x v‖ ≤ 4 * ‖v‖ ^ 2 / Real.sqrt n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h1 : ‖acc x v‖ ^ 2 ≤ (4 * ‖v‖ ^ 2 / Real.sqrt n) ^ 2 := by
    rw [norm_sq_eq_sum_blk]
    have hterm : ∀ j : Lvl n, ‖blk (acc x v) j‖ ^ 2 ≤
        (4 / Real.sqrt n) ^ 2 * (‖v‖ ^ 2 * ‖blk v j‖ ^ 2) := by
      intro j
      have h2 : blk (acc x v) j = accJ x v j := blk_unblk _ j
      have h3 := norm_accJ_le hn x v j
      have h4 : ‖blk v j‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_blk_le v j) 2
      rw [h2]
      calc ‖accJ x v j‖ ^ 2 ≤ (4 * ‖blk v j‖ ^ 2 / Real.sqrt n) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ = (4 / Real.sqrt n) ^ 2 * (‖blk v j‖ ^ 2 * ‖blk v j‖ ^ 2) := by ring
        _ ≤ (4 / Real.sqrt n) ^ 2 * (‖v‖ ^ 2 * ‖blk v j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (sq_nonneg _))
              (sq_nonneg _)
    calc ∑ j : Lvl n, ‖blk (acc x v) j‖ ^ 2
        ≤ ∑ j : Lvl n, (4 / Real.sqrt n) ^ 2 * (‖v‖ ^ 2 * ‖blk v j‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (4 / Real.sqrt n) ^ 2 * (‖v‖ ^ 2 * ∑ j : Lvl n, ‖blk v j‖ ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (4 * ‖v‖ ^ 2 / Real.sqrt n) ^ 2 := by
          rw [← norm_sq_eq_sum_blk]
          ring
  exact le_of_sq_le_sq h1 (by positivity)

/-- **The Hessian form through the curve.** For a `C²` function `W`,
`⟨v, D(grad W)(x) v⟩ = (W ∘ γ)''(0) - ⟨grad W(x), γ''(0)⟩` and `⟨grad W(x), v⟩ = (W ∘ γ)'(0)`. -/
theorem hess_via_curve (hn : 1 ≤ n) {W : Point (dn n) → ℝ} (hW : ContDiff ℝ 2 W)
    (x v : Point (dn n)) :
    ⟪gradient W x, v⟫ = deriv (fun s => W (gam x v s)) 0 ∧
      ⟪v, fderiv ℝ (gradient W) x v⟫ =
        deriv (deriv fun s => W (gam x v s)) 0 - ⟪gradient W x, acc x v⟫ := by
  obtain ⟨h1, h2⟩ := curve_second_deriv hW (contDiff_two_of_infty (contDiff_gam x v))
  rw [gam_zero, deriv_gam_zero hn, deriv2_gam_zero] at h2
  rw [gam_zero, deriv_gam_zero hn] at h1
  exact ⟨h1.symm, by rw [h2]; ring⟩

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Prop42.Line ====================

section

/-!
# First and second derivatives of functions of one variable (Fact 5 and the gate)

Zhou, Suzuki, arXiv:2611.05813, proof of Proposition 4.2 (2) (pp. 28–29). The source bounds
gradients and Hessians of products and compositions (Fact 5, and the function
`M = τ^{-1} log Σ_p 2 cosh(τ z_p)` of the gate). Here the same bounds are stated for functions of
one real variable, at the point `0`; they are applied to the restrictions of the fields, gates and
loads to a curve.

* `F5 f a`: `f` is `C²`, `|f(0)| ≤ 1`, `|f'(0)| ≤ a`, `|f''(0)| ≤ a²`. Products add the
  parameters (Fact 5).
* Composition with a function whose first two derivatives are bounded.
* `|M'(0)| ≤ max |z_p'(0)|` and `|M''(0)| ≤ max |z_p''(0)| + 2 τ max |z_p'(0)|²`.
* A `C^∞` function that is constant to the left of `A` and to the right of `B` has bounded first
  and second derivatives.
-/

open scoped Topology ContDiff

namespace SampQueryLB.Dev.Prop42

/-! ## Products and compositions -/

section Calc

variable {f g ρ : ℝ → ℝ}

lemma abs_add3 (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

lemma hasDerivAt_c2 (hf : ContDiff ℝ 2 f) (t : ℝ) : HasDerivAt f (deriv f t) t :=
  (hf.differentiable (by norm_num) t).hasDerivAt

lemma hasDerivAt_deriv_c2 (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  (hf.differentiable_deriv_two t).hasDerivAt

lemma deriv_mul_c2 (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    deriv (fun t => f t * g t) = fun t => deriv f t * g t + f t * deriv g t :=
  funext fun t => by
    have h : HasDerivAt (fun t => f t * g t) (deriv f t * g t + f t * deriv g t) t :=
      (hasDerivAt_c2 hf t).mul (hasDerivAt_c2 hg t)
    exact h.deriv

lemma d2_mul (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    deriv (deriv fun t => f t * g t) 0 =
      deriv (deriv f) 0 * g 0 + 2 * deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0 := by
  have h1 : HasDerivAt (fun t => deriv f t * g t)
      (deriv (deriv f) 0 * g 0 + deriv f 0 * deriv g 0) 0 :=
    (hasDerivAt_deriv_c2 hf 0).mul (hasDerivAt_c2 hg 0)
  have h2 : HasDerivAt (fun t => f t * deriv g t)
      (deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0) 0 :=
    (hasDerivAt_c2 hf 0).mul (hasDerivAt_deriv_c2 hg 0)
  have h3 : HasDerivAt (fun t => deriv f t * g t + f t * deriv g t)
      (deriv (deriv f) 0 * g 0 + deriv f 0 * deriv g 0 +
        (deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0)) 0 := h1.add h2
  rw [deriv_mul_c2 hf hg, h3.deriv]
  ring

lemma deriv_comp_c2 (hρ : ContDiff ℝ 2 ρ) (hf : ContDiff ℝ 2 f) :
    deriv (fun t => ρ (f t)) = fun t => deriv ρ (f t) * deriv f t :=
  funext fun t => by
    have h : HasDerivAt (fun t => ρ (f t)) (deriv ρ (f t) * deriv f t) t :=
      (hasDerivAt_c2 hρ (f t)).comp t (hasDerivAt_c2 hf t)
    exact h.deriv

lemma d2_comp (hρ : ContDiff ℝ 2 ρ) (hf : ContDiff ℝ 2 f) :
    deriv (deriv fun t => ρ (f t)) 0 =
      deriv (deriv ρ) (f 0) * deriv f 0 ^ 2 + deriv ρ (f 0) * deriv (deriv f) 0 := by
  have h1 : HasDerivAt (fun t => deriv ρ (f t)) (deriv (deriv ρ) (f 0) * deriv f 0) 0 :=
    (hasDerivAt_deriv_c2 hρ (f 0)).comp 0 (hasDerivAt_c2 hf 0)
  have h2 : HasDerivAt (fun t => deriv ρ (f t) * deriv f t)
      (deriv (deriv ρ) (f 0) * deriv f 0 * deriv f 0 + deriv ρ (f 0) * deriv (deriv f) 0) 0 :=
    h1.mul (hasDerivAt_deriv_c2 hf 0)
  rw [deriv_comp_c2 hρ hf, h2.deriv]
  ring

lemma deriv_const_mul_c2 (c : ℝ) (hf : ContDiff ℝ 2 f) :
    deriv (fun t => c * f t) = fun t => c * deriv f t :=
  funext fun t => by
    have h : HasDerivAt (fun t => c * f t) (c * deriv f t) t := (hasDerivAt_c2 hf t).const_mul c
    exact h.deriv

lemma d2_const_mul (c : ℝ) (hf : ContDiff ℝ 2 f) :
    deriv (deriv fun t => c * f t) 0 = c * deriv (deriv f) 0 := by
  have h : HasDerivAt (fun t => c * deriv f t) (c * deriv (deriv f) 0) 0 :=
    (hasDerivAt_deriv_c2 hf 0).const_mul c
  rw [deriv_const_mul_c2 c hf, h.deriv]

lemma hasDerivAt_finset_sum' {ι : Type*} (s : Finset ι) (A : ι → ℝ → ℝ) (A' : ι → ℝ) (x : ℝ)
    (h : ∀ i ∈ s, HasDerivAt (A i) (A' i) x) :
    HasDerivAt (fun y => ∑ i ∈ s, A i y) (∑ i ∈ s, A' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 : HasDerivAt (fun y => A i y + ∑ j ∈ s, A j y) (A' i + ∑ j ∈ s, A' j) x := h1.add h2
    have e : (fun y => ∑ j ∈ insert i s, A j y) = fun y => A i y + ∑ j ∈ s, A j y :=
      funext fun y => Finset.sum_insert hi
    rw [e, Finset.sum_insert hi]
    exact h3

/-- Functions that agree near `0` have the same value and the same first two derivatives at
`0`. -/
lemma jet_congr (h : f =ᶠ[nhds 0] g) :
    f 0 = g 0 ∧ deriv f 0 = deriv g 0 ∧ deriv (deriv f) 0 = deriv (deriv g) 0 :=
  ⟨h.eq_of_nhds, h.deriv_eq, h.deriv.deriv_eq⟩

/-- Composition with a function whose first two derivatives are bounded by `c`. -/
lemma comp_bounds (hρ : ContDiff ℝ 2 ρ) (hf : ContDiff ℝ 2 f) {c a a2 : ℝ}
    (hc1 : ∀ r, |deriv ρ r| ≤ c) (hc2 : ∀ r, |deriv (deriv ρ) r| ≤ c)
    (h1 : |deriv f 0| ≤ a) (h2 : |deriv (deriv f) 0| ≤ a2) :
    |deriv (fun t => ρ (f t)) 0| ≤ c * a ∧
      |deriv (deriv fun t => ρ (f t)) 0| ≤ c * a ^ 2 + c * a2 := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc1 0)
  have ha0 : 0 ≤ a := (abs_nonneg _).trans h1
  constructor
  · rw [deriv_comp_c2 hρ hf]
    show |deriv ρ (f 0) * deriv f 0| ≤ c * a
    rw [abs_mul]
    exact mul_le_mul (hc1 _) h1 (abs_nonneg _) hc0
  · rw [d2_comp hρ hf]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_pow]
      exact mul_le_mul (hc2 _) (pow_le_pow_left₀ (abs_nonneg _) h1 2) (by positivity) hc0
    · rw [abs_mul]
      exact mul_le_mul (hc1 _) h2 (abs_nonneg _) hc0

end Calc

/-! ## Fact 5 -/

/-- `f` is `C²` with `|f(0)| ≤ 1`, `|f'(0)| ≤ a` and `|f''(0)| ≤ a²`. -/
structure F5 (f : ℝ → ℝ) (a : ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  val : |f 0| ≤ 1
  der1 : |deriv f 0| ≤ a
  der2 : |deriv (deriv f) 0| ≤ a ^ 2

namespace F5

variable {f g : ℝ → ℝ} {a b : ℝ}

lemma nonneg (h : F5 f a) : 0 ≤ a := (abs_nonneg _).trans h.der1

lemma mono (h : F5 f a) (hab : a ≤ b) : F5 f b :=
  ⟨h.smooth, h.val, h.der1.trans hab, h.der2.trans (pow_le_pow_left₀ h.nonneg hab 2)⟩

lemma one : F5 (fun _ : ℝ => (1 : ℝ)) 0 := by
  refine ⟨contDiff_const, by simp, by simp, ?_⟩
  have h : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := funext fun t => deriv_const t 1
  rw [h]
  simp

/-- **Fact 5.** The parameters add under products. -/
lemma mul (hf : F5 f a) (hg : F5 g b) : F5 (fun t => f t * g t) (a + b) where
  smooth := hf.smooth.mul hg.smooth
  val := by
    show |f 0 * g 0| ≤ 1
    rw [abs_mul]
    exact mul_le_one₀ hf.val (abs_nonneg _) hg.val
  der1 := by
    rw [deriv_mul_c2 hf.smooth hg.smooth]
    show |deriv f 0 * g 0 + f 0 * deriv g 0| ≤ a + b
    have h1 : |deriv f 0 * g 0| ≤ a * 1 := by
      rw [abs_mul]
      exact mul_le_mul hf.der1 hg.val (abs_nonneg _) hf.nonneg
    have h2 : |f 0 * deriv g 0| ≤ 1 * b := by
      rw [abs_mul]
      exact mul_le_mul hf.val hg.der1 (abs_nonneg _) zero_le_one
    have h3 := abs_add_le (deriv f 0 * g 0) (f 0 * deriv g 0)
    linarith
  der2 := by
    rw [d2_mul hf.smooth hg.smooth]
    have ha := hf.nonneg
    have hb := hg.nonneg
    have h1 : |deriv (deriv f) 0 * g 0| ≤ a ^ 2 * 1 := by
      rw [abs_mul]
      exact mul_le_mul hf.der2 hg.val (abs_nonneg _) (sq_nonneg a)
    have h2 : |2 * deriv f 0 * deriv g 0| ≤ 2 * a * b := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hf.der1 zero_le_two) hg.der1 (abs_nonneg _)
        (mul_nonneg zero_le_two ha)
    have h3 : |f 0 * deriv (deriv g) 0| ≤ 1 * b ^ 2 := by
      rw [abs_mul]
      exact mul_le_mul hf.val hg.der2 (abs_nonneg _) zero_le_one
    have h4 := abs_add3 (deriv (deriv f) 0 * g 0) (2 * deriv f 0 * deriv g 0)
      (f 0 * deriv (deriv g) 0)
    have h5 : (a + b) ^ 2 = a ^ 2 * 1 + 2 * a * b + 1 * b ^ 2 := by ring
    rw [h5]
    linarith

lemma prod {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (A : ι → ℝ)
    (h : ∀ i ∈ s, F5 (F i) (A i)) : F5 (fun t => ∏ i ∈ s, F i t) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F5.one
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 := h1.mul h2
    have e : (fun t => ∏ j ∈ insert i s, F j t) = fun t => F i t * ∏ j ∈ s, F j t :=
      funext fun t => Finset.prod_insert hi
    rw [e, Finset.sum_insert hi]
    exact h3

/-- A `C²` function that agrees with an `F5` function near `0`. -/
lemma congr (hg : ContDiff ℝ 2 g) (h : g =ᶠ[nhds 0] f) (hf : F5 f a) : F5 g a := by
  obtain ⟨e0, e1, e2⟩ := jet_congr h
  exact ⟨hg, by rw [e0]; exact hf.val, by rw [e1]; exact hf.der1, by rw [e2]; exact hf.der2⟩

/-- A `C²` function that vanishes near `0`. -/
lemma of_eventually_zero (hg : ContDiff ℝ 2 g) (h : g =ᶠ[nhds 0] fun _ => 0) {a : ℝ}
    (ha : 0 ≤ a) : F5 g a := by
  obtain ⟨e0, e1, e2⟩ := jet_congr h
  have hd : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext fun t => deriv_const t 0
  refine ⟨hg, ?_, ?_, ?_⟩
  · rw [e0, abs_zero]
    exact zero_le_one
  · rw [e1, deriv_const, abs_zero]
    exact ha
  · rw [e2, hd, deriv_const, abs_zero]
    positivity

/-- Composition of a function bounded by `1`, with first two derivatives bounded by `c`, with a
function of derivatives `≤ a`, `≤ a2`. -/
lemma comp {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hf : ContDiff ℝ 2 f) {c a1 a2 A : ℝ}
    (hb : ∀ r, |ρ r| ≤ 1) (hc1 : ∀ r, |deriv ρ r| ≤ c) (hc2 : ∀ r, |deriv (deriv ρ) r| ≤ c)
    (h1 : |deriv f 0| ≤ a1) (h2 : |deriv (deriv f) 0| ≤ a2) (hA1 : c * a1 ≤ A)
    (hA2 : c * a1 ^ 2 + c * a2 ≤ A ^ 2) : F5 (fun t => ρ (f t)) A := by
  obtain ⟨h3, h4⟩ := comp_bounds hρ hf hc1 hc2 h1 h2
  have hcomp : ContDiff ℝ 2 (fun t => ρ (f t)) := hρ.comp hf
  exact ⟨hcomp, hb _, h3.trans hA1, h4.trans hA2⟩

end F5

/-! ## Bounded derivatives -/

/-- A smooth function that is constant to the left of `A` and to the right of `B` has bounded
first and second derivatives. -/
lemma exists_deriv_bound {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {A B cl cr : ℝ}
    (hl : ∀ r, r < A → ρ r = cl) (hr : ∀ r, B < r → ρ r = cr) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |deriv ρ r| ≤ C ∧ |deriv (deriv ρ) r| ≤ C := by
  have hρ1 : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.1 hρ).2
  have hρ2 : ContDiff ℝ ∞ (deriv (deriv ρ)) := (contDiff_infty_iff_deriv.1 hρ1).2
  have hout : ∀ r, r ∉ Set.Icc A B → deriv ρ r = 0 ∧ deriv (deriv ρ) r = 0 := by
    intro r hrn
    have hcases : r < A ∨ B < r := by
      by_contra hcon
      exact hrn ⟨not_lt.1 fun h => hcon (Or.inl h), not_lt.1 fun h => hcon (Or.inr h)⟩
    have hev : ∃ c : ℝ, ρ =ᶠ[nhds r] fun _ => c := by
      rcases hcases with h | h
      · exact ⟨cl, Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy => hl y hy⟩
      · exact ⟨cr, Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy => hr y hy⟩
    obtain ⟨c, hc⟩ := hev
    have hd : deriv (fun _ : ℝ => c) = fun _ => 0 := funext fun t => deriv_const t c
    constructor
    · rw [hc.deriv_eq, deriv_const]
    · rw [hc.deriv.deriv_eq, hd, deriv_const]
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hρ1.continuous.continuousOn (s := Set.Icc A B))
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hρ2.continuous.continuousOn (s := Set.Icc A B))
  refine ⟨max (max C1 C2) 0, le_max_right _ _, fun r => ?_⟩
  by_cases hrI : r ∈ Set.Icc A B
  · have h1 := hC1 r hrI
    have h2 := hC2 r hrI
    rw [Real.norm_eq_abs] at h1 h2
    exact ⟨h1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      h2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · obtain ⟨h1, h2⟩ := hout r hrI
    rw [h1, h2, abs_zero]
    exact ⟨le_max_right _ _, le_max_right _ _⟩

/-! ## The function `M = τ^{-1} log Σ_p 2 cosh(τ z_p)` -/

lemma abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  rw [Real.abs_sinh, ← Real.cosh_abs x]
  exact (Real.sinh_lt_cosh _).le

/-- `|M'(0)| ≤ m₁` and `|M''(0)| ≤ m₂ + 2 τ m₁²` when `|z_p'(0)| ≤ m₁`, `|z_p''(0)| ≤ m₂`. -/
theorem logsumcosh_bounds {ι : Type*} [Fintype ι] [Nonempty ι] {τ : ℝ} (hτ : 0 < τ)
    (z : ι → ℝ → ℝ) (hz : ∀ p, ContDiff ℝ 2 (z p)) {m1 m2 : ℝ}
    (h1 : ∀ p, |deriv (z p) 0| ≤ m1) (h2 : ∀ p, |deriv (deriv (z p)) 0| ≤ m2) :
    ContDiff ℝ 2 (fun t => (1 / τ) * Real.log (∑ p, 2 * Real.cosh (τ * z p t))) ∧
      |deriv (fun t => (1 / τ) * Real.log (∑ p, 2 * Real.cosh (τ * z p t))) 0| ≤ m1 ∧
      |deriv (deriv fun t => (1 / τ) * Real.log (∑ p, 2 * Real.cosh (τ * z p t))) 0| ≤
        m2 + 2 * τ * m1 ^ 2 := by
  obtain ⟨p0⟩ := (inferInstance : Nonempty ι)
  have hm1 : 0 ≤ m1 := (abs_nonneg _).trans (h1 p0)
  have hm2 : 0 ≤ m2 := (abs_nonneg _).trans (h2 p0)
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, S = fun t => ∑ p, 2 * Real.cosh (τ * z p t) := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ S1 : ℝ → ℝ, S1 = fun t =>
      ∑ p, 2 * (Real.sinh (τ * z p t) * (τ * deriv (z p) t)) := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, S2 = ∑ p, 2 * (Real.cosh (τ * z p 0) * (τ * deriv (z p) 0) *
      (τ * deriv (z p) 0) + Real.sinh (τ * z p 0) * (τ * deriv (deriv (z p)) 0)) := ⟨_, rfl⟩
  have hSpos : ∀ t, 0 < S t := fun t => by
    rw [hS]
    exact Finset.sum_pos (fun p _ => mul_pos two_pos (Real.cosh_pos _)) Finset.univ_nonempty
  have hSc : ContDiff ℝ 2 S := by
    rw [hS]
    exact ContDiff.sum fun p _ => contDiff_const.mul ((contDiff_const.mul (hz p)).cosh)
  have hSd : ∀ t, HasDerivAt S (S1 t) t := by
    intro t
    rw [hS, hS1]
    exact hasDerivAt_finset_sum' Finset.univ (fun p y => 2 * Real.cosh (τ * z p y))
      (fun p => 2 * (Real.sinh (τ * z p t) * (τ * deriv (z p) t))) t
      fun p _ => (((hasDerivAt_c2 (hz p) t).const_mul τ).cosh).const_mul 2
  have hS1d : HasDerivAt S1 S2 0 := by
    rw [hS1, hS2]
    exact hasDerivAt_finset_sum' Finset.univ
      (fun p y => 2 * (Real.sinh (τ * z p y) * (τ * deriv (z p) y)))
      (fun p => 2 * (Real.cosh (τ * z p 0) * (τ * deriv (z p) 0) * (τ * deriv (z p) 0) +
        Real.sinh (τ * z p 0) * (τ * deriv (deriv (z p)) 0))) 0
      fun p _ => ((((hasDerivAt_c2 (hz p) 0).const_mul τ).sinh).mul
        ((hasDerivAt_deriv_c2 (hz p) 0).const_mul τ)).const_mul 2
  have hLd : ∀ t, HasDerivAt (fun t => Real.log (S t)) (S1 t / S t) t := fun t =>
    (hSd t).log (hSpos t).ne'
  have hMc : ContDiff ℝ 2 (fun t => (1 / τ) * Real.log (S t)) :=
    contDiff_const.mul (hSc.log fun t => (hSpos t).ne')
  have hMd : ∀ t, HasDerivAt (fun t => (1 / τ) * Real.log (S t)) ((1 / τ) * (S1 t / S t)) t :=
    fun t => (hLd t).const_mul (1 / τ)
  have hMfun : deriv (fun t => (1 / τ) * Real.log (S t)) = fun t => (1 / τ) * (S1 t / S t) :=
    funext fun t => (hMd t).deriv
  have hq : HasDerivAt (fun t => S1 t / S t) ((S2 * S 0 - S1 0 * S1 0) / S 0 ^ 2) 0 :=
    hS1d.div (hSd 0) (hSpos 0).ne'
  have hM2 : HasDerivAt (fun t => (1 / τ) * (S1 t / S t))
      ((1 / τ) * ((S2 * S 0 - S1 0 * S1 0) / S 0 ^ 2)) 0 := hq.const_mul (1 / τ)
  -- the bounds
  have hS0 := hSpos 0
  have hb1 : |S1 0| ≤ τ * m1 * S 0 := by
    rw [hS1, hS]
    show |∑ p, 2 * (Real.sinh (τ * z p 0) * (τ * deriv (z p) 0))| ≤
      τ * m1 * ∑ p, 2 * Real.cosh (τ * z p 0)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hτ]
    have h3 := abs_sinh_le_cosh (τ * z p 0)
    have h4 : |Real.sinh (τ * z p 0)| * (τ * |deriv (z p) 0|) ≤
        Real.cosh (τ * z p 0) * (τ * m1) :=
      mul_le_mul h3 (mul_le_mul_of_nonneg_left (h1 p) hτ.le) (by positivity)
        (Real.cosh_pos _).le
    linarith
  have hb2 : |S2| ≤ (τ ^ 2 * m1 ^ 2 + τ * m2) * S 0 := by
    rw [hS2, hS]
    show |∑ p, 2 * (Real.cosh (τ * z p 0) * (τ * deriv (z p) 0) * (τ * deriv (z p) 0) +
        Real.sinh (τ * z p 0) * (τ * deriv (deriv (z p)) 0))| ≤
      (τ ^ 2 * m1 ^ 2 + τ * m2) * ∑ p, 2 * Real.cosh (τ * z p 0)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    have hc := Real.cosh_pos (τ * z p 0)
    have h3 := abs_sinh_le_cosh (τ * z p 0)
    have h5 : |Real.cosh (τ * z p 0) * (τ * deriv (z p) 0) * (τ * deriv (z p) 0)| ≤
        Real.cosh (τ * z p 0) * (τ ^ 2 * m1 ^ 2) := by
      have e : Real.cosh (τ * z p 0) * (τ * deriv (z p) 0) * (τ * deriv (z p) 0) =
          Real.cosh (τ * z p 0) * (τ ^ 2 * deriv (z p) 0 ^ 2) := by ring
      rw [e, abs_mul, abs_of_pos hc, abs_mul, abs_of_nonneg (sq_nonneg τ), abs_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (h1 p) 2) (sq_nonneg τ)) hc.le
    have h6 : |Real.sinh (τ * z p 0) * (τ * deriv (deriv (z p)) 0)| ≤
        Real.cosh (τ * z p 0) * (τ * m2) := by
      rw [abs_mul, abs_mul, abs_of_pos hτ]
      exact mul_le_mul h3 (mul_le_mul_of_nonneg_left (h2 p) hτ.le) (by positivity) hc.le
    rw [abs_mul, abs_two]
    have h7 := abs_add_le (Real.cosh (τ * z p 0) * (τ * deriv (z p) 0) * (τ * deriv (z p) 0))
      (Real.sinh (τ * z p 0) * (τ * deriv (deriv (z p)) 0))
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hS] at hMc
    exact hMc
  · have e : deriv (fun t => (1 / τ) * Real.log (S t)) 0 = (1 / τ) * (S1 0 / S 0) := (hMd 0).deriv
    rw [hS] at e
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / τ), abs_div]
    have hS0' : |(fun t => ∑ p, 2 * Real.cosh (τ * z p t)) 0| = S 0 := by
      rw [hS]
      exact abs_of_pos (by rw [hS] at hS0; exact hS0)
    rw [hS0', one_div, inv_mul_le_iff₀ hτ, div_le_iff₀ hS0]
    linarith
  · have e : deriv (deriv fun t => (1 / τ) * Real.log (S t)) 0 =
        (1 / τ) * ((S2 * S 0 - S1 0 * S1 0) / S 0 ^ 2) := by
      rw [hMfun]
      exact hM2.deriv
    rw [hS] at e
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / τ), abs_div, abs_pow]
    have hS0' : |(fun t => ∑ p, 2 * Real.cosh (τ * z p t)) 0| = S 0 := by
      rw [hS]
      exact abs_of_pos (by rw [hS] at hS0; exact hS0)
    rw [hS0', one_div, inv_mul_le_iff₀ hτ, div_le_iff₀ (by positivity)]
    have h8 : |S2 * S 0 - S1 0 * S1 0| ≤ |S2| * S 0 + |S1 0| * |S1 0| := by
      have h9 := abs_sub (S2 * S 0) (S1 0 * S1 0)
      rw [abs_mul, abs_mul, abs_of_pos hS0] at h9
      exact h9
    have h10 : |S1 0| * |S1 0| ≤ (τ * m1 * S 0) * (τ * m1 * S 0) :=
      mul_le_mul hb1 hb1 (abs_nonneg _) (by positivity)
    have h11 : |S2| * S 0 ≤ (τ ^ 2 * m1 ^ 2 + τ * m2) * S 0 * S 0 :=
      mul_le_mul_of_nonneg_right hb2 hS0.le
    have h12 : |(S2 * (fun t => ∑ p, 2 * Real.cosh (τ * z p t)) 0 - S1 0 * S1 0)| =
        |S2 * S 0 - S1 0 * S1 0| := by rw [hS]
    rw [h12]
    linarith

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Prop42.FieldLine ====================

section

/-!
# The fields along the curve (the bounds (24))

Zhou, Suzuki, arXiv:2611.05813, proof of Proposition 4.2 (2), (24) (p. 28):
`‖grad H_{i,p}‖ ≤ C √n / (p³ S_i)` and `‖Hess H_{i,p}‖ ≤ C / p²` on the admissible event.

Along the curve `γ = γ_{x,v}` of `Curve.lean`, near `t = 0`:

* if every block `j ≥ k` of `x` has norm at least `0.6 √n`, then
  `H_{k,p}(γ(t)) = Π_{j ≥ k} χ((R_j + α_j t)/√n) · F_{k,p}(u(t))`, where `u(t)` is a simultaneous
  rotation with speeds `ω_j ≤ ‖v‖/(0.6 √n)`;
* otherwise `H_{k,p}(γ(t)) = 0`.

With `|F_{k,p}| ≤ M = C_f n / (p⁴ S_k²)` on the admissible event, Fact 5 for the radial factors
and `rot_bounds` give, for `ν = ‖v‖/√n`,
`|(H_{k,p} ∘ γ)'(0)| ≤ C_f (c + 6) n ν / (p³ S_k)` and
`|(H_{k,p} ∘ γ)''(0)| ≤ C_f (c + 6)² n ν² / p²`, where `c` bounds `|χ'|` and `|χ''|`.
-/

open scoped RealInnerProductSpace Topology

namespace SampQueryLB.Dev.Prop42

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## The field as a product -/

lemma feat_eq_smul_angVec (i : Lvl n) (p : Deg n) (y : Point (dn n)) :
    feat i p y = Ccut i y • angVec i p (dir y) := by
  ext k'
  show (if k'.1 = (i, p) then
      Real.sqrt n * aa n k'.1.1 k'.1.2 * Ccut k'.1.1 y * tensorPow k'.1.1 k'.1.2.1 (dir y) k'.2
    else 0) =
    Ccut i y * (if k'.1 = (i, p) then
      Real.sqrt n * aa n k'.1.1 k'.1.2 * tensorPow k'.1.1 k'.1.2.1 (dir y) k'.2 else 0)
  by_cases h : k'.1 = (i, p)
  · have hC : Ccut k'.1.1 y = Ccut i y := congrArg (fun q : Lvl n × Deg n => Ccut q.1 y) h
    rw [if_pos h, if_pos h, hC]
    ring
  · rw [if_neg h, if_neg h, mul_zero]

/-- `H_{i,p}(y) = C_i(y) F_{i,p}(y_i/‖y_i‖, …)`. -/
lemma fieldp_eq_mul (Ξ : Coef n) (i : Lvl n) (p : Deg n) (y : Point (dn n)) :
    fieldp Ξ i p y = Ccut i y * angF Ξ i p (dir y) := by
  unfold fieldp
  rw [feat_eq_smul_angVec, real_inner_smul_right, inner_angVec]

lemma contDiff_two_rot (Ξ : Coef n) (i : Lvl n) (p : Deg n) (e f : Lvl n → Point n)
    (om : Lvl n → ℝ) : ContDiff ℝ 2 (fun s : ℝ => angF Ξ i p (rotU e f om s)) := by
  have h : (fun s : ℝ => angF Ξ i p (rotU e f om s)) = fun s : ℝ =>
      Real.sqrt n * aa n i p * ∑ ι : Fin (p.1 * S n i) → Fin n,
        Ξ ⟨(i, p), ι⟩ * ∏ m : Fin (p.1 * S n i),
          (Real.cos (om (sl i p m) * s) * e (sl i p m) (ι m) +
            Real.sin (om (sl i p m) * s) * f (sl i p m) (ι m)) := by
    funext s
    rw [angF_eq]
    rfl
  rw [h]
  fun_prop

lemma contDiff_two_fieldp_gam (Ξ : Coef n) (k : Lvl n) (p : Deg n) (x v : Point (dn n)) :
    ContDiff ℝ 2 (fun t => fieldp Ξ k p (gam x v t)) := by
  have h := (contDiff_fieldp_joint k p).comp ((contDiff_prodMk_right Ξ).comp (contDiff_gam x v))
  exact contDiff_two_of_infty h

/-! ## The curve in a large block and in a small block -/

lemma blk_gam_big {x : Point (dn n)} {j : Lvl n} (h : 0.6 * Real.sqrt n ≤ ‖blk x j‖)
    (v : Point (dn n)) (t : ℝ) :
    blk (gam x v t) j = (‖blk x j‖ + cA x v j * t) • cRho x v j t := by
  rw [blk_gam]
  unfold gamJ
  rw [if_pos h]

lemma norm_blk_gam_big (hn : 1 ≤ n) {x : Point (dn n)} {j : Lvl n}
    (h : 0.6 * Real.sqrt n ≤ ‖blk x j‖) (v : Point (dn n)) {t : ℝ}
    (ht : 0 < ‖blk x j‖ + cA x v j * t) :
    ‖blk (gam x v t) j‖ = ‖blk x j‖ + cA x v j * t := by
  have hx0 : blk x j ≠ 0 := norm_pos_iff.1 (big_pos hn h)
  rw [blk_gam_big h, norm_smul, norm_cRho hx0, mul_one, Real.norm_eq_abs, abs_of_pos ht]

lemma dir_gam_big (hn : 1 ≤ n) {x : Point (dn n)} {j : Lvl n}
    (h : 0.6 * Real.sqrt n ≤ ‖blk x j‖) (v : Point (dn n)) {t : ℝ}
    (ht : 0 < ‖blk x j‖ + cA x v j * t) : dir (gam x v t) j = cRho x v j t := by
  unfold dir
  rw [norm_blk_gam_big hn h v ht, blk_gam_big h, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

lemma abs_cA_le (x v : Point (dn n)) (j : Lvl n) : |cA x v j| ≤ ‖v‖ := by
  unfold cA
  have h1 := abs_real_inner_le_norm (dir x j) (blk v j)
  have h2 := norm_dir_le x j
  have h3 := norm_blk_le v j
  calc |⟪dir x j, blk v j⟫| ≤ ‖dir x j‖ * ‖blk v j‖ := h1
    _ ≤ 1 * ‖v‖ := mul_le_mul h2 h3 (norm_nonneg _) zero_le_one
    _ = ‖v‖ := one_mul _

lemma cOm_bounds (hn : 1 ≤ n) {x : Point (dn n)} {j : Lvl n}
    (h : 0.6 * Real.sqrt n ≤ ‖blk x j‖) (v : Point (dn n)) :
    0 ≤ cOm x v j ∧ cOm x v j ≤ ‖v‖ / (0.6 * Real.sqrt n) := by
  have hR := big_pos hn h
  have hx0 : blk x j ≠ 0 := norm_pos_iff.1 hR
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h1 : ‖cW x v j‖ ≤ ‖blk v j‖ := by
    have h2 := norm_blk_v_sq hx0 v
    have h3 : ‖cW x v j‖ ^ 2 ≤ ‖blk v j‖ ^ 2 := by
      rw [h2]
      linarith [sq_nonneg (cA x v j)]
    exact le_of_sq_le_sq h3 (norm_nonneg _)
  have h4 := norm_blk_le v j
  have hden : (0 : ℝ) < 0.6 * Real.sqrt n := by positivity
  unfold cOm
  refine ⟨div_nonneg (norm_nonneg _) hR.le, ?_⟩
  rw [div_le_div_iff₀ hR hden]
  exact mul_le_mul (h1.trans h4) h hden.le (norm_nonneg v)

/-- Near `t = 0` the curve stays in the region where a small block is cut off. -/
lemma eventually_small_block (hn : 1 ≤ n) (x v : Point (dn n)) {j : Lvl n}
    (hsmall : ¬ 0.6 * Real.sqrt n ≤ ‖blk x j‖) :
    ∀ᶠ t : ℝ in nhds 0, ‖blk (gam x v t) j‖ < 0.65 * Real.sqrt n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hc : Continuous fun t : ℝ => ‖blk x j + t • blk v j‖ := by fun_prop
  have h0 : ‖blk x j + (0 : ℝ) • blk v j‖ < 0.65 * Real.sqrt n := by
    rw [zero_smul, add_zero]
    linarith [not_le.1 hsmall]
  filter_upwards [(hc.tendsto 0).eventually (Iio_mem_nhds h0)] with t ht
  have hb : blk (gam x v t) j = blk x j + t • blk v j := by
    rw [blk_gam]
    unfold gamJ
    rw [if_neg hsmall]
  rw [hb]
  exact ht

/-- Near `t = 0` the radius of every large block stays positive. -/
lemma eventually_big_pos (hn : 1 ≤ n) (x v : Point (dn n)) (k : Lvl n)
    (hbig : ∀ j : Lvl n, k ≤ j → 0.6 * Real.sqrt n ≤ ‖blk x j‖) :
    ∀ᶠ t : ℝ in nhds 0, ∀ j : Lvl n, k ≤ j → 0 < ‖blk x j‖ + cA x v j * t := by
  refine Filter.eventually_all.2 fun j => ?_
  by_cases hj : k ≤ j
  · have hc : Continuous fun t : ℝ => ‖blk x j‖ + cA x v j * t := by fun_prop
    have h0 : (0 : ℝ) < ‖blk x j‖ + cA x v j * 0 := by
      rw [mul_zero, add_zero]
      exact big_pos hn (hbig j hj)
    exact ((hc.tendsto 0).eventually (Ioi_mem_nhds h0)).mono fun t ht _ => ht
  · exact Filter.Eventually.of_forall fun t h => absurd h hj

/-! ## The field along the curve, near `t = 0` -/

lemma fieldp_gam_eventually_zero (hn : 1 ≤ n) (Ξ : Coef n) (k : Lvl n) (p : Deg n)
    (x v : Point (dn n)) {j : Lvl n} (hj : k ≤ j)
    (hsmall : ¬ 0.6 * Real.sqrt n ≤ ‖blk x j‖) :
    (fun t => fieldp Ξ k p (gam x v t)) =ᶠ[nhds 0] fun _ => 0 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  filter_upwards [eventually_small_block hn x v hsmall] with t ht
  have hχ : chiCut (‖blk (gam x v t) j‖ / Real.sqrt n) = 0 := by
    refine chiCut_of_le ?_
    rw [div_le_iff₀ hs]
    exact ht.le
  have hC : Ccut k (gam x v t) = 0 :=
    le_antisymm ((Ccut_le_factor k _ hj).trans hχ.le) (Ccut_nonneg k _)
  rw [fieldp_eq_mul, hC, zero_mul]

lemma fieldp_gam_eventually_big (hn : 1 ≤ n) (Ξ : Coef n) (k : Lvl n) (p : Deg n)
    (x v : Point (dn n)) (hbig : ∀ j : Lvl n, k ≤ j → 0.6 * Real.sqrt n ≤ ‖blk x j‖) :
    (fun t => fieldp Ξ k p (gam x v t)) =ᶠ[nhds 0] fun t =>
      (∏ j ∈ Finset.univ.filter (fun j : Lvl n => k ≤ j),
          chiCut ((‖blk x j‖ + cA x v j * t) / Real.sqrt n)) *
        angF Ξ k p (rotU (fun j => dir x j) (cWh x v) (cOm x v) t) := by
  filter_upwards [eventually_big_pos hn x v k hbig] with t ht
  have hC : Ccut k (gam x v t) = ∏ j ∈ Finset.univ.filter (fun j : Lvl n => k ≤ j),
      chiCut ((‖blk x j‖ + cA x v j * t) / Real.sqrt n) := by
    unfold Ccut
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : k ≤ j := (Finset.mem_filter.1 hj).2
    rw [norm_blk_gam_big hn (hbig j hj') v (ht j hj')]
  have hA : angF Ξ k p (dir (gam x v t)) =
      angF Ξ k p (rotU (fun j => dir x j) (cWh x v) (cOm x v) t) :=
    angF_congr Ξ k p fun j hj => dir_gam_big hn (hbig j hj) v (ht j hj)
  rw [fieldp_eq_mul, hC, hA]

/-! ## The bounds (24) -/

lemma arith1 {b X cx E ν : ℝ} (hb : 0 ≤ b) (hbX : b ≤ X) (hcx : 0 ≤ cx) (hE : E ≤ 2.72)
    (hν : 0 ≤ ν) : b * (cx + 1) * ν + E * (X * (ν / 0.6)) ≤ ν * X * (cx + 6) := by
  have hX : 0 ≤ X := hb.trans hbX
  have h1 : b * ((cx + 1) * ν) ≤ X * ((cx + 1) * ν) :=
    mul_le_mul_of_nonneg_right hbX (mul_nonneg (by linarith) hν)
  have h2 : E * (X * (ν / 0.6)) ≤ 5 * (X * ν) := by
    have e : E * (X * (ν / 0.6)) = E / 0.6 * (X * ν) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hX hν)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  linarith

lemma arith2 {b X cx E ν : ℝ} (hb : 0 ≤ b) (hbX : b ≤ X) (hcx : 0 ≤ cx) (hE0 : 0 ≤ E)
    (hE : E ≤ 2.72) (hν : 0 ≤ ν) :
    (b * (cx + 1) * ν) ^ 2 + 2 * (b * (cx + 1) * ν) * (E * (X * (ν / 0.6))) +
      2 * E * (X * (ν / 0.6)) ^ 2 ≤ ν ^ 2 * X ^ 2 * (cx + 6) ^ 2 := by
  have hX : 0 ≤ X := hb.trans hbX
  have hcν : 0 ≤ (cx + 1) * ν := mul_nonneg (by linarith) hν
  have hA0 : 0 ≤ b * (cx + 1) * ν := by
    rw [mul_assoc]
    exact mul_nonneg hb hcν
  have hA : b * (cx + 1) * ν ≤ X * (cx + 1) * ν := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hbX hcν
  have hB0 : 0 ≤ E * (X * (ν / 0.6)) :=
    mul_nonneg hE0 (mul_nonneg hX (div_nonneg hν (by norm_num)))
  have hB : E * (X * (ν / 0.6)) ≤ 5 * (X * ν) := by
    have e : E * (X * (ν / 0.6)) = E / 0.6 * (X * ν) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hX hν)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have h1 : (b * (cx + 1) * ν) ^ 2 ≤ (X * (cx + 1) * ν) ^ 2 := pow_le_pow_left₀ hA0 hA 2
  have h2 : (b * (cx + 1) * ν) * (E * (X * (ν / 0.6))) ≤ (X * (cx + 1) * ν) * (5 * (X * ν)) :=
    mul_le_mul hA hB hB0 (hA0.trans hA)
  have h3 : 2 * E * (X * (ν / 0.6)) ^ 2 ≤ 16 * (X * ν) ^ 2 := by
    have e : 2 * E * (X * (ν / 0.6)) ^ 2 = 2 * E / 0.36 * (X * ν) ^ 2 := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have h4 : ν ^ 2 * X ^ 2 * (cx + 6) ^ 2 = (X * (cx + 1) * ν) ^ 2 +
      2 * ((X * (cx + 1) * ν) * (5 * (X * ν))) + 16 * (X * ν) ^ 2 + 9 * (X * ν) ^ 2 := by ring
  have h5 : 0 ≤ 9 * (X * ν) ^ 2 := by positivity
  rw [h4]
  linarith

lemma thr_eq (c : Consts) (n : ℕ) (k : Lvl n) (p : Deg n) :
    thr c n k p = c.Cf * n / ((p.1 : ℝ) ^ 4 * (S n k : ℝ) ^ 2) := by
  have hP7 := seven_le_PP n
  have hS1 : (1 : ℝ) ≤ (S n k : ℝ) := by exact_mod_cast S_pos n k
  have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by
    have h := four_le_deg p
    exact_mod_cast (by omega : 1 ≤ p.1)
  have hb1 : (1 : ℝ) ≤ ((hh n - k + 1 : ℕ) : ℝ) := by
    have h : 1 ≤ hh n - k + 1 := by omega
    exact_mod_cast h
  have hl : 0 < Real.log (2 * (PP n : ℝ) * S n k) := by
    refine Real.log_pos ?_
    have h1 : (7 : ℝ) * 1 ≤ (PP n : ℝ) * S n k := mul_le_mul hP7 hS1 (by norm_num) (by linarith)
    linarith
  have hr : 0 < Real.sqrt (((hh n - k + 1 : ℕ) : ℝ) * Real.log (2 * (PP n : ℝ) * S n k)) :=
    Real.sqrt_pos.2 (mul_pos (by linarith) hl)
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = Real.sqrt (((hh n - k + 1 : ℕ) : ℝ) *
      Real.log (2 * (PP n : ℝ) * S n k)) := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := by
    rw [hrd]
    exact hr.ne'
  have h1 : thr c n k p = c.Cf * n * (1 / ((p.1 : ℝ) ^ 4 * (S n k : ℝ) ^ 2 * r)) * r := by
    rw [hrd]
    rfl
  rw [h1, one_div, mul_inv, mul_assoc (c.Cf * n), inv_mul_cancel_right₀ hr0, div_eq_mul_inv]

/-- **The bounds (24) along the curve.** -/
theorem fieldp_gam_bounds (hn : 1 ≤ n) (c : Consts) (hCf : 0 < c.Cf) {cx : ℝ}
    (hcx : ∀ r, |deriv chiCut r| ≤ cx ∧ |deriv (deriv chiCut) r| ≤ cx) {Ξ : Coef n}
    (hΞ : Ξ ∈ Eadm c n) (x v : Point (dn n)) (k : Lvl n) (p : Deg n) :
    |deriv (fun t => fieldp Ξ k p (gam x v t)) 0| ≤
        c.Cf * (cx + 6) * n * (‖v‖ / Real.sqrt n) / ((p.1 : ℝ) ^ 3 * S n k) ∧
      |deriv (deriv fun t => fieldp Ξ k p (gam x v t)) 0| ≤
        c.Cf * (cx + 6) ^ 2 * n * (‖v‖ / Real.sqrt n) ^ 2 / (p.1 : ℝ) ^ 2 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcx0 : 0 ≤ cx := (abs_nonneg _).trans (hcx 0).1
  have hS1 : (1 : ℝ) ≤ (S n k : ℝ) := by exact_mod_cast S_pos n k
  have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by
    have h := four_le_deg p
    exact_mod_cast (by omega : 1 ≤ p.1)
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = ‖v‖ / Real.sqrt n := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := by
    rw [hν]
    exact div_nonneg (norm_nonneg _) hs.le
  rw [← hν]
  have hB1 : 0 ≤ c.Cf * (cx + 6) * n * ν / ((p.1 : ℝ) ^ 3 * S n k) := by positivity
  have hB2 : 0 ≤ c.Cf * (cx + 6) ^ 2 * n * ν ^ 2 / (p.1 : ℝ) ^ 2 := by positivity
  by_cases hbig : ∀ j : Lvl n, k ≤ j → 0.6 * Real.sqrt n ≤ ‖blk x j‖
  · -- the product representation
    obtain ⟨Cg, hCg⟩ : ∃ Cg : ℝ → ℝ, Cg = fun t => ∏ j ∈ Finset.univ.filter (fun j : Lvl n => k ≤ j),
        chiCut ((‖blk x j‖ + cA x v j * t) / Real.sqrt n) := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, T = fun t =>
        angF Ξ k p (rotU (fun j => dir x j) (cWh x v) (cOm x v) t) := ⟨_, rfl⟩
    have hrep : (fun t => fieldp Ξ k p (gam x v t)) =ᶠ[nhds 0] fun t => Cg t * T t := by
      rw [hCg, hT]
      exact fieldp_gam_eventually_big hn Ξ k p x v hbig
    obtain ⟨_, e1, e2⟩ := jet_congr hrep
    rw [e1, e2]
    -- the radial factors
    have hχ2 : ContDiff ℝ 2 chiCut := contDiff_two_of_infty contDiff_chiCut
    have hfac : ∀ j : Lvl n, F5 (fun t : ℝ =>
        chiCut ((‖blk x j‖ + cA x v j * t) / Real.sqrt n)) ((cx + 1) * ν) := by
      intro j
      have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (‖blk x j‖ + cA x v j * t) / Real.sqrt n)
          (cA x v j / Real.sqrt n) t := fun t => (hasDerivAt_affine _ _ t).div_const _
      have hfun : deriv (fun t : ℝ => (‖blk x j‖ + cA x v j * t) / Real.sqrt n) =
          fun _ => cA x v j / Real.sqrt n := funext fun t => (hd t).deriv
      have hc2 : ContDiff ℝ 2 (fun t : ℝ => (‖blk x j‖ + cA x v j * t) / Real.sqrt n) := by
        fun_prop
      refine F5.comp hχ2 hc2 (c := cx) (a1 := ν) (a2 := 0)
        (fun r => abs_le.2 ⟨by linarith [chiCut_nonneg r], chiCut_le_one r⟩)
        (fun r => (hcx r).1) (fun r => (hcx r).2) ?_ ?_ ?_ ?_
      · rw [hfun, abs_div, abs_of_pos hs, hν]
        exact div_le_div_of_nonneg_right (abs_cA_le x v j) hs.le
      · rw [hfun, deriv_const, abs_zero]
      · linarith [mul_nonneg hcx0 hν0]
      · have e : ((cx + 1) * ν) ^ 2 =
            cx * ν ^ 2 + cx * 0 + (cx ^ 2 * ν ^ 2 + cx * ν ^ 2 + ν ^ 2) := by ring
        have h1 := mul_nonneg (sq_nonneg cx) (sq_nonneg ν)
        have h2 := mul_nonneg hcx0 (sq_nonneg ν)
        have h3 := sq_nonneg ν
        rw [e]
        linarith
    obtain ⟨b, hb⟩ : ∃ b : ℕ, b = hh n - k + 1 := ⟨_, rfl⟩
    have hCgF : F5 Cg ((b : ℝ) * (cx + 1) * ν) := by
      have h1 := F5.prod (Finset.univ.filter (fun j : Lvl n => k ≤ j))
        (fun j t => chiCut ((‖blk x j‖ + cA x v j * t) / Real.sqrt n))
        (fun _ => (cx + 1) * ν) fun j _ => hfac j
      rw [Finset.sum_const, card_levels_ge, nsmul_eq_mul, ← hb, ← mul_assoc] at h1
      rw [hCg]
      exact h1
    -- the angular factor
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = thr c n k p := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ν / 0.6 := ⟨_, rfl⟩
    have hunit : ∀ s : ℝ, ∀ j : Lvl n, k ≤ j →
        ‖rotU (fun j => dir x j) (cWh x v) (cOm x v) s j‖ = 1 := fun s j hj =>
      norm_cRho (norm_pos_iff.1 (big_pos hn (hbig j hj))) v s
    have hMb : ∀ u : Lvl n → Point n, (∀ j, k ≤ j → ‖u j‖ = 1) → |angF Ξ k p u| ≤ M := by
      intro u hu
      rw [hM]
      exact hΞ k p u hu
    have hrot := rot_bounds Ξ k p (e := fun j => dir x j) (f := cWh x v) (cOm x v) (Mb := M)
      (W := W) (fun j _ => norm_dir_le x j) (fun j _ => norm_cWh_le x v j) hunit hMb
      (fun j hj => by
        obtain ⟨h1, h2⟩ := cOm_bounds hn (hbig j hj) v
        rw [abs_of_nonneg h1, hW, hν]
        calc cOm x v j ≤ ‖v‖ / (0.6 * Real.sqrt n) := h2
          _ = ‖v‖ / Real.sqrt n / 0.6 := by rw [div_div, mul_comm]) 0
    have hT2 : ContDiff ℝ 2 T := by
      rw [hT]
      exact contDiff_two_rot Ξ k p _ _ _
    have hT0 : |T 0| ≤ M := by
      rw [hT]
      exact hMb _ (hunit 0)
    have hT1 : |deriv T 0| ≤ Real.exp 1 * ((p.1 : ℝ) * S n k * W) * M := by
      rw [hT]
      exact hrot.2.2.1
    have hT1' : |deriv T 0| ≤ Real.exp 1 * ((p.1 : ℝ) * S n k * W) * M := hT1
    have hTd2 : |deriv (deriv T) 0| ≤ 2 * Real.exp 1 * ((p.1 : ℝ) * S n k * W) ^ 2 * M := by
      rw [hT]
      exact hrot.2.2.2
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hT0
    -- sizes
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (p.1 : ℝ) * S n k := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (b : ℝ) * (cx + 1) * ν := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp 1 := ⟨_, rfl⟩
    have hE0 : 0 ≤ E := by
      rw [hE]
      exact (Real.exp_pos 1).le
    have hE1 : E ≤ 2.72 := by
      rw [hE]
      have h := Real.exp_one_lt_d9
      linarith
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hbX : (b : ℝ) ≤ X := by
      have h1 : b ≤ S n k := by
        rw [hb, S_eq_sig]
        exact le_sig (one_le_KK n) _
      have h2 : (b : ℝ) ≤ (S n k : ℝ) := by exact_mod_cast h1
      rw [hX]
      calc (b : ℝ) ≤ (S n k : ℝ) := h2
        _ = 1 * (S n k : ℝ) := (one_mul _).symm
        _ ≤ (p.1 : ℝ) * (S n k : ℝ) := mul_le_mul_of_nonneg_right hp1 (by linarith)
    have hX0 : 0 < X := by
      rw [hX]
      positivity
    have hMX : M * X = c.Cf * n / ((p.1 : ℝ) ^ 3 * S n k) := by
      rw [hM, thr_eq, hX]
      have hp0 : (p.1 : ℝ) ≠ 0 := by linarith
      have hS0 : (S n k : ℝ) ≠ 0 := by linarith
      field_simp
    have hMX2 : M * X ^ 2 = c.Cf * n / (p.1 : ℝ) ^ 2 := by
      rw [hM, thr_eq, hX]
      have hp0 : (p.1 : ℝ) ≠ 0 := by linarith
      have hS0 : (S n k : ℝ) ≠ 0 := by linarith
      field_simp
    rw [← hX, ← hE] at hT1 hTd2
    have hW' : X * W = X * (ν / 0.6) := by rw [hW]
    rw [← ha] at hCgF
    constructor
    · rw [deriv_mul_c2 hCgF.smooth hT2]
      show |deriv Cg 0 * T 0 + Cg 0 * deriv T 0| ≤ _
      have h1 : |deriv Cg 0 * T 0| ≤ a * M := by
        rw [abs_mul]
        exact mul_le_mul hCgF.der1 hT0 (abs_nonneg _) hCgF.nonneg
      have h2 : |Cg 0 * deriv T 0| ≤ 1 * (E * (X * W) * M) := by
        rw [abs_mul]
        exact mul_le_mul hCgF.val hT1 (abs_nonneg _) zero_le_one
      have h3 := abs_add_le (deriv Cg 0 * T 0) (Cg 0 * deriv T 0)
      have h4 := arith1 hb0 hbX hcx0 hE1 hν0
      rw [← ha, ← hW'] at h4
      have h5 : (a + E * (X * W)) * M ≤ ν * X * (cx + 6) * M := mul_le_mul_of_nonneg_right h4 hM0
      have h6 : ν * X * (cx + 6) * M = c.Cf * (cx + 6) * n * ν / ((p.1 : ℝ) ^ 3 * S n k) := by
        have e : ν * X * (cx + 6) * M = (cx + 6) * ν * (M * X) := by ring
        rw [e, hMX]
        ring
      rw [← h6]
      linarith
    · rw [d2_mul hCgF.smooth hT2]
      have h1 : |deriv (deriv Cg) 0 * T 0| ≤ a ^ 2 * M := by
        rw [abs_mul]
        exact mul_le_mul hCgF.der2 hT0 (abs_nonneg _) (sq_nonneg a)
      have h2 : |2 * deriv Cg 0 * deriv T 0| ≤ 2 * a * (E * (X * W) * M) := by
        rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hCgF.der1 zero_le_two) hT1 (abs_nonneg _)
          (mul_nonneg zero_le_two hCgF.nonneg)
      have h3 : |Cg 0 * deriv (deriv T) 0| ≤ 1 * (2 * E * (X * W) ^ 2 * M) := by
        rw [abs_mul]
        exact mul_le_mul hCgF.val hTd2 (abs_nonneg _) zero_le_one
      have h4 := abs_add3 (deriv (deriv Cg) 0 * T 0) (2 * deriv Cg 0 * deriv T 0)
        (Cg 0 * deriv (deriv T) 0)
      have h5 := arith2 hb0 hbX hcx0 hE0 hE1 hν0
      rw [← ha, ← hW'] at h5
      have h6 : (a ^ 2 + 2 * a * (E * (X * W)) + 2 * E * (X * W) ^ 2) * M ≤
          ν ^ 2 * X ^ 2 * (cx + 6) ^ 2 * M := mul_le_mul_of_nonneg_right h5 hM0
      have h7 : ν ^ 2 * X ^ 2 * (cx + 6) ^ 2 * M =
          c.Cf * (cx + 6) ^ 2 * n * ν ^ 2 / (p.1 : ℝ) ^ 2 := by
        have e : ν ^ 2 * X ^ 2 * (cx + 6) ^ 2 * M = (cx + 6) ^ 2 * ν ^ 2 * (M * X ^ 2) := by ring
        rw [e, hMX2]
        ring
      rw [← h7]
      linarith
  · -- a small block: the field vanishes near `t = 0`
    obtain ⟨j, hj⟩ := not_forall.1 hbig
    obtain ⟨hkj, hsmall⟩ := Classical.not_imp.1 hj
    obtain ⟨_, e1, e2⟩ := jet_congr (fieldp_gam_eventually_zero hn Ξ k p x v hkj hsmall)
    have hd : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext fun t => deriv_const t 0
    rw [e1, e2, hd, deriv_const, abs_zero]
    exact ⟨hB1, hB2⟩

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Prop42.Arith ====================

section

/-!
# Proposition 4.2: the parameter bounds

Zhou, Suzuki, arXiv:2611.05813, Proposition 4.2 (3) and the last two assertions (pp. 27, 29–30):
the amplitudes `β_i` decrease, `log S_0 = O((log n)^{2/3})` and `min a_{i,p} = n^{-o(1)}`.
(The bound `β_h ≥ n^{-1/16}` is `eventually_beta_ge`.)

By (18), `β_0 = η_* λ` and, for `i ≥ 1`, `β_i = η_* λ / s_i` with `s_1 = D_0 / β_0` and
`s_{i+1} = s_i + D_i / β_i`. Since `D_i ≥ 1 > β_0`, the sequence decreases.
-/

open Filter

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC

/-! ## The amplitudes decrease -/

/-- `D_j ≥ 1`. -/
lemma one_le_DD (c : Consts) (hCg : 1 ≤ c.Cg) (n j : ℕ) : 1 ≤ DD c n j := by
  have hQ := QQ_two_le n
  have hQ1 : (1 : ℝ) ≤ (QQ n : ℝ) := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = hh n - j + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmh : m ≤ hh n + 1 := by omega
  obtain ⟨Sr, hSr⟩ : ∃ Sr : ℝ, Sr = ∑ k ∈ Finset.range m, (KK n : ℝ) ^ k := ⟨_, rfl⟩
  obtain ⟨hS1, hS⟩ := sumK_bounds n hm1 hmh
  rw [← hSr] at hS1 hS
  have hP1 : (1 : ℝ) ≤ (PP n : ℝ) := by
    rw [PP_cast]
    exact one_le_pow₀ hQ1
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hL1 : (1 : ℝ) / 2 ≤ Real.log (2 * PP n) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hL2 : (1 : ℝ) / 2 ≤ Real.log (2 * PP n * Sr) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by
      have h1 := mul_le_mul hP1 hS1 zero_le_one (by linarith : (0 : ℝ) ≤ (PP n : ℝ))
      linarith))
  have hsq : (1 : ℝ) / 2 ≤ Real.sqrt (Real.log (2 * PP n)) := by
    have h1 : Real.sqrt ((1 / 2 : ℝ) ^ 2) ≤ Real.sqrt (Real.log (2 * PP n)) :=
      Real.sqrt_le_sqrt (by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hDD : DD c n j = c.Cg * (PP n : ℝ) ^ 5 * (m : ℝ) * Real.sqrt (Real.log (2 * PP n)) * 100 *
      Sr ^ 3 * Real.log (2 * PP n * Sr) := by
    unfold DD epsG
    rw [hSr, hm]
    ring
  have hP5 : (1 : ℝ) ≤ (PP n : ℝ) ^ 5 := one_le_pow₀ hP1
  have hS3 : (1 : ℝ) ≤ Sr ^ 3 := one_le_pow₀ hS1
  rw [hDD]
  have hx : (1 : ℝ) ≤ c.Cg * (PP n : ℝ) ^ 5 * (m : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCg hP5) hmR
  have hy : (50 : ℝ) ≤ c.Cg * (PP n : ℝ) ^ 5 * (m : ℝ) * Real.sqrt (Real.log (2 * PP n)) * 100 := by
    have h1 := mul_le_mul hx hsq (by norm_num) (by linarith)
    linarith
  have hz : (50 : ℝ) ≤ c.Cg * (PP n : ℝ) ^ 5 * (m : ℝ) * Real.sqrt (Real.log (2 * PP n)) * 100 *
      Sr ^ 3 := by
    have h1 := mul_le_mul hy hS3 zero_le_one (by linarith)
    linarith
  have hw := mul_le_mul hz hL2 (by norm_num) (by linarith)
  linarith

lemma betaAux_succ_fst (c : Consts) (n i : ℕ) :
    (betaAux c n (i + 1)).1 = c.eta * lamN c n * ((betaAux c n (i + 1)).2)⁻¹ := rfl

lemma betaAux_succ_snd (c : Consts) (n i : ℕ) :
    (betaAux c n (i + 1)).2 = (betaAux c n i).2 + DD c n i / (betaAux c n i).1 := rfl

lemma betaAux_snd_pos (c : Consts) (n : ℕ) (hθ0 : 0 < c.eta * lamN c n)
    (hD : ∀ j, 0 < DD c n j) (i : ℕ) : 0 < (betaAux c n (i + 1)).2 := by
  induction i with
  | zero =>
    have e : (betaAux c n (0 + 1)).2 = 0 + DD c n 0 / (c.eta * lamN c n) := rfl
    rw [e, zero_add]
    exact div_pos (hD 0) hθ0
  | succ i ih =>
    rw [betaAux_succ_snd, betaAux_succ_fst]
    exact add_pos ih (div_pos (hD _) (mul_pos hθ0 (inv_pos.2 ih)))

/-- **Proposition 4.2 (3), first part.** The amplitudes decrease. -/
theorem beta_succ_lt (c : Consts) (hCg : 1 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hlam : 0 < c.lam) (hlam1 : c.lam ≤ 1 / 2) (n i : ℕ) : beta c n (i + 1) < beta c n i := by
  have hlamN : 0 < lamN c n := div_pos hlam (by positivity)
  have hθ0 : 0 < c.eta * lamN c n := mul_pos hη hlamN
  have hD : ∀ j, 0 < DD c n j := fun j => (DD_le c hCg n j).1
  cases i with
  | zero =>
    have e1 : beta c n (0 + 1) = c.eta * lamN c n * (0 + DD c n 0 / (c.eta * lamN c n))⁻¹ := rfl
    have e0 : beta c n 0 = c.eta * lamN c n := rfl
    have hlamN1 : lamN c n ≤ 1 / 2 := by
      unfold lamN
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ ((hh n : ℝ) + 1) ^ 2 := by
        have h2 : (0 : ℝ) ≤ (hh n : ℝ) := Nat.cast_nonneg _
        exact one_le_pow₀ (by linarith)
      linarith
    have hθ1 : c.eta * lamN c n < 1 := by
      have h1 : c.eta * lamN c n ≤ 1 * (1 / 2) := mul_le_mul hη1 hlamN1 hlamN.le zero_le_one
      linarith
    have h1D := one_le_DD c hCg n 0
    rw [e1, e0, zero_add, inv_div, ← mul_div_assoc, div_lt_iff₀ (hD 0)]
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hθ1 h1D) hθ0
  | succ i =>
    have hs := betaAux_snd_pos c n hθ0 hD i
    have hs' := betaAux_snd_pos c n hθ0 hD (i + 1)
    have e1 : beta c n (i + 1 + 1) = c.eta * lamN c n * ((betaAux c n (i + 1 + 1)).2)⁻¹ := rfl
    have e0 : beta c n (i + 1) = c.eta * lamN c n * ((betaAux c n (i + 1)).2)⁻¹ := rfl
    have hlt : (betaAux c n (i + 1)).2 < (betaAux c n (i + 1 + 1)).2 := by
      rw [betaAux_succ_snd c n (i + 1)]
      have hβ : 0 < (betaAux c n (i + 1)).1 := by
        rw [betaAux_succ_fst]
        exact mul_pos hθ0 (inv_pos.2 hs)
      have h1 := div_pos (hD (i + 1)) hβ
      linarith
    rw [e1, e0]
    exact mul_lt_mul_of_pos_left ((inv_lt_inv₀ hs' hs).2 hlt) hθ0

/-! ## `log S_0` and the amplitudes `a_{i,p}` -/

/-- `log S_0 ≤ (log n)^{2/3}` for large `n`. -/
theorem eventually_log_S0_le :
    ∀ᶠ n : ℕ in atTop, Real.log (S n 0) ≤ 1 * Real.log n ^ ((2 : ℝ) / 3) := by
  filter_upwards [tendsto_tt.eventually_ge_atTop 32] with n ht
  have hQ := QQ_two_le n
  have hScast : (S n 0 : ℝ) = ∑ k ∈ Finset.range (hh n + 1), (KK n : ℝ) ^ k := by
    unfold S
    simp
  obtain ⟨hS1, hS⟩ := sumK_bounds n (m := hh n + 1) (by omega) le_rfl
  rw [← hScast] at hS1 hS
  have h1 : Real.log (S n 0) ≤ ((74 * (hh n + 1) : ℕ) : ℝ) * Real.log (QQ n) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hS
  have hlogQ : Real.log (QQ n) = ((hh n + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [QQ_cast, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_two_lt_d9
    linarith
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hh1 : (hh n : ℝ) + 1 ≤ tt n / 16 := by linarith [hh_le n]
  have hh0 : (0 : ℝ) ≤ (hh n : ℝ) + 1 := by positivity
  have htt : Real.log n ^ ((2 : ℝ) / 3) = tt n ^ 2 := by
    unfold tt
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.log_natCast_nonneg n)]
    norm_num
  rw [one_mul, htt]
  have h2 : ((hh n : ℝ) + 1) ^ 2 ≤ (tt n / 16) ^ 2 := pow_le_pow_left₀ hh0 hh1 2
  calc Real.log (S n 0) ≤ ((74 * (hh n + 1) : ℕ) : ℝ) * Real.log (QQ n) := h1
    _ = 74 * ((hh n : ℝ) + 1) ^ 2 * Real.log 2 := by
        rw [hlogQ]
        push_cast
        ring
    _ ≤ 74 * (tt n / 16) ^ 2 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hlog2 hlog20 (by positivity)
    _ ≤ tt n ^ 2 := by
        have h3 := sq_nonneg (tt n)
        have e : 74 * (tt n / 16) ^ 2 * 1 = 74 / 256 * tt n ^ 2 := by ring
        rw [e]
        linarith

/-- `a_{i,p} ≥ n^{-ε}` for large `n`. -/
theorem eventually_aa_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Lvl n) (p : Deg n), (n : ℝ) ^ (-ε) ≤ aa n i p := by
  filter_upwards [eventually_QQ_pow_le 322 (half_pos hε),
    eventually_QQ_pow_hh_le 222 (half_pos hε), eventually_ge_atTop 1] with n h1 h2 hn i p
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ := QQ_two_le n
  have hQ0 : (0 : ℝ) < (QQ n : ℝ) := by linarith
  have hpow : (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) ≤ (n : ℝ) ^ ε := by
    rw [pow_add]
    calc (QQ n : ℝ) ^ 322 * (QQ n : ℝ) ^ (222 * (hh n + 1))
        ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
          mul_le_mul h1 h2 (pow_pos hQ0 _).le (Real.rpow_nonneg hn0.le _)
      _ = (n : ℝ) ^ ε := by
          rw [← Real.rpow_add hn0]
          congr 1
          ring
  calc (n : ℝ) ^ (-ε) = 1 / (n : ℝ) ^ ε := by rw [Real.rpow_neg hn0.le, one_div]
    _ ≤ 1 / (QQ n : ℝ) ^ (322 + 222 * (hh n + 1)) :=
        one_div_le_one_div_of_le (pow_pos hQ0 _) hpow
    _ ≤ aa n i p := aa_ge n i p

end SampQueryLB.Dev

end

-- ==================== P2M.SampQueryLB.Prop42.Consts ====================

section

/-!
# Constants and parameters for the Hessian bounds

Zhou, Suzuki, arXiv:2611.05813, §4.1 and the proof of Proposition 4.2 (pp. 24–29).

* One constant `c₀` bounds the first two derivatives of `χ`, `J`, `g` and the second derivative
  of the truncation (each is constant outside a compact interval).
* `|phi| ≤ 2` for the truncation.
* `β_k ≤ β_0 = η_* λ ≤ λ ≤ 1/2` and `Σ_{j<k} D_j / β_j ≤ λ / β_k` (from (18)).
* `Σ_{p ∈ 𝒫} p^{-2} ≤ 1`.
-/

open scoped Topology

namespace SampQueryLB.Dev.Prop42

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate

/-! ## The fixed functions -/

lemma chiCut_of_ge {r : ℝ} (h : 1 ≤ r) : chiCut r = 0 := by
  rw [chiCut_eq, Gcut_of_nonpos (a := 1 - r) (by linarith), mul_zero]

lemma Jcut_of_ge {r : ℝ} (h : 0.925 ≤ r) : Jcut r = 0 := by
  rw [Jcut_eq, G2_of_nonpos (a := 0.925 - r) (by linarith), mul_zero]

lemma gCut_of_ge {t : ℝ} (h : 1 ≤ t) : gCut t = 0 := G2_of_nonpos (by linarith) _

lemma phiD_of_ge {s : ℝ} (h : 2 ≤ |s|) : phiD s = 0 := G2_of_nonpos (by linarith) _

lemma phiD_nonneg (s : ℝ) : 0 ≤ phiD s := G2_nonneg _ _

lemma phiD_le_one (s : ℝ) : phiD s ≤ 1 := G2_le_one _ _

/-- One constant bounds the first two derivatives of `χ`, `J`, `g` and the derivative of the
integrand of the truncation. -/
theorem exists_cut_const : ∃ c0 : ℝ, 0 ≤ c0 ∧
    (∀ r, |deriv chiCut r| ≤ c0 ∧ |deriv (deriv chiCut) r| ≤ c0) ∧
    (∀ r, |deriv Jcut r| ≤ c0 ∧ |deriv (deriv Jcut) r| ≤ c0) ∧
    (∀ r, |deriv gCut r| ≤ c0 ∧ |deriv (deriv gCut) r| ≤ c0) ∧
    (∀ r, |deriv phiD r| ≤ c0) := by
  obtain ⟨C1, h10, h1⟩ := exists_deriv_bound contDiff_chiCut (A := 0.65) (B := 1) (cl := 0)
    (cr := 0) (fun r hr => chiCut_of_le hr.le) (fun r hr => chiCut_of_ge hr.le)
  obtain ⟨C2, h20, h2⟩ := exists_deriv_bound contDiff_Jcut (A := 0.725) (B := 0.925) (cl := 0)
    (cr := 0) (fun r hr => Jcut_of_le hr.le) (fun r hr => Jcut_of_ge hr.le)
  obtain ⟨C3, h30, h3⟩ := exists_deriv_bound contDiff_gCut (A := 1 / 2) (B := 1) (cl := 1)
    (cr := 0) (fun r hr => gCut_eq_one hr.le) (fun r hr => gCut_of_ge hr.le)
  obtain ⟨C4, h40, h4⟩ := exists_deriv_bound contDiff_phiD (A := -2) (B := 2) (cl := 0)
    (cr := 0)
    (fun r hr => phiD_of_ge (by
      rw [abs_of_neg (by linarith)]
      linarith))
    (fun r hr => phiD_of_ge (by
      rw [abs_of_pos (by linarith)]
      linarith))
  refine ⟨C1 + C2 + C3 + C4, by linarith, fun r => ⟨?_, ?_⟩, fun r => ⟨?_, ?_⟩,
    fun r => ⟨?_, ?_⟩, fun r => ?_⟩
  · linarith [(h1 r).1]
  · linarith [(h1 r).2]
  · linarith [(h2 r).1]
  · linarith [(h2 r).2]
  · linarith [(h3 r).1]
  · linarith [(h3 r).2]
  · linarith [(h4 r).1]

/-! ## The truncation -/

lemma deriv_phiTrunc : deriv phiTrunc = phiD := funext fun t => (hasDerivAt_phiTrunc t).deriv

lemma phiTrunc_zero : phiTrunc 0 = 0 := by
  unfold phiTrunc
  exact intervalIntegral.integral_same

/-- `|phi| ≤ 2`. -/
lemma abs_phiTrunc_le (t : ℝ) : |phiTrunc t| ≤ 2 := by
  have hc : Continuous phiD := contDiff_phiD.continuous
  have hbound : ∀ a b : ℝ, |∫ s in a..b, phiD s| ≤ |b - a| := by
    intro a b
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
      (f := phiD) (fun s _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (phiD_nonneg s)]
        exact phiD_le_one s)
    rw [Real.norm_eq_abs, one_mul] at h
    exact h
  have hint : ∀ a b : ℝ, IntervalIntegrable phiD MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hphi : ∀ u : ℝ, phiTrunc u = ∫ s in (0 : ℝ)..u, phiD s := fun u => rfl
  by_cases h1 : 2 ≤ t
  · have hz : ∫ s in (2 : ℝ)..t, phiD s = 0 := by
      have h0 : Set.EqOn phiD (fun _ => 0) (Set.uIcc 2 t) := by
        intro s hs
        rw [Set.uIcc_of_le h1] at hs
        exact phiD_of_ge (by
          rw [abs_of_nonneg (by linarith [hs.1])]
          exact hs.1)
      rw [intervalIntegral.integral_congr h0]
      simp
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 2) (hint 2 t)
    rw [hphi, ← hsplit, hz, add_zero]
    have h3 := hbound 0 2
    rw [sub_zero, abs_two] at h3
    exact h3
  · by_cases h2 : t ≤ -2
    · have hz : ∫ s in (-2 : ℝ)..t, phiD s = 0 := by
        have h0 : Set.EqOn phiD (fun _ => 0) (Set.uIcc (-2) t) := by
          intro s hs
          rw [Set.uIcc_of_ge h2] at hs
          exact phiD_of_ge (by
            rw [abs_of_nonpos (by linarith [hs.2])]
            linarith [hs.2])
        rw [intervalIntegral.integral_congr h0]
        simp
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 (-2)) (hint (-2) t)
      rw [hphi, ← hsplit, hz, add_zero]
      have h3 := hbound 0 (-2)
      rw [sub_zero, abs_neg, abs_two] at h3
      exact h3
    · have h3 := hbound 0 t
      rw [sub_zero] at h3
      rw [hphi]
      refine h3.trans ?_
      rw [abs_le]
      constructor <;> linarith [not_le.1 h1, not_le.1 h2]

/-! ## The amplitudes -/

section Beta

variable (c : Consts) (hCg : 1 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1) (hlam : 0 < c.lam)
  (hlam1 : c.lam ≤ 1 / 2) (n : ℕ)

include hlam in
lemma lamN_pos : 0 < lamN c n := div_pos hlam (by positivity)

include hlam1 in
lemma lamN_le_half : lamN c n ≤ 1 / 2 := by
  unfold lamN
  rw [div_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ ((hh n : ℝ) + 1) ^ 2 := by
    have h2 : (0 : ℝ) ≤ (hh n : ℝ) := Nat.cast_nonneg _
    exact one_le_pow₀ (by linarith)
  linarith

include hCg hη hη1 hlam hlam1 in
lemma beta_le_beta_zero (k : ℕ) : beta c n k ≤ beta c n 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (beta_succ_lt c hCg hη hη1 hlam hlam1 n k).le.trans ih

include hCg hη hη1 hlam hlam1 in
/-- `β_k ≤ λ`. -/
lemma beta_le_lamN (k : ℕ) : beta c n k ≤ lamN c n := by
  have h0 := beta_le_beta_zero c hCg hη hη1 hlam hlam1 n k
  have e : beta c n 0 = c.eta * lamN c n := rfl
  have hl := lamN_pos c hlam n
  rw [e] at h0
  have h1 : c.eta * lamN c n ≤ 1 * lamN c n := mul_le_mul_of_nonneg_right hη1 hl.le
  linarith

end Beta

variable {n : ℕ}

lemma filter_lt_succ (i : Lvl n) :
    Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ) + 1) =
      insert i (Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ))) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (Fin.ext h1)
  · rintro (h1 | h1)
    · rw [h1]
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt h1

lemma notMem_filter_lt (i : Lvl n) :
    i ∉ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (i : ℕ)) := by
  rw [Finset.mem_filter]
  exact fun h => lt_irrefl _ h.2

/-- `Σ_{j<m} D_j/β_j` is the second component of `betaAux`. -/
lemma betaAux_snd_eq (c : Consts) : ∀ m : ℕ, m ≤ hh n + 1 →
    (betaAux c n m).2 = ∑ j ∈ Finset.univ.filter (fun j : Lvl n => (j : ℕ) < m),
      DD c n j / beta c n j := by
  intro m
  induction m with
  | zero =>
    intro _
    have h0 : Finset.univ.filter (fun j : Lvl n => (j : ℕ) < 0) = ∅ := by
      ext j
      simp
    rw [h0, Finset.sum_empty]
    rfl
  | succ m ih =>
    intro hm
    have hm' : m < hh n + 1 := hm
    have e := filter_lt_succ (⟨m, hm'⟩ : Lvl n)
    have hni := notMem_filter_lt (⟨m, hm'⟩ : Lvl n)
    have e' : Finset.univ.filter (fun j : Lvl n => (j : ℕ) < m + 1) =
        insert (⟨m, hm'⟩ : Lvl n) (Finset.univ.filter (fun j : Lvl n => (j : ℕ) < m)) := e
    rw [e', Finset.sum_insert hni, ← ih (Nat.le_of_lt hm'), betaAux_succ_snd, add_comm]
    rfl

/-- `Σ_{j<k} D_j/β_j ≤ λ/β_k`. -/
lemma sum_gate_param_le (c : Consts) (hCg : 1 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hlam : 0 < c.lam) (k : Lvl n) :
    ∑ j ∈ Finset.univ.filter (fun j : Lvl n => j < k), DD c n j / beta c n j ≤
      lamN c n / beta c n k := by
  have hl := lamN_pos c hlam n
  have hθ0 : 0 < c.eta * lamN c n := mul_pos hη hl
  have hD : ∀ j, 0 < DD c n j := fun j => (DD_le c hCg n j).1
  have hfil : Finset.univ.filter (fun j : Lvl n => j < k) =
      Finset.univ.filter (fun j : Lvl n => (j : ℕ) < (k : ℕ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.lt_def
  rw [hfil, ← betaAux_snd_eq c (k : ℕ) (Nat.le_of_lt k.2)]
  have hβ := Gate.beta_pos c hCg hη hlam n k
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (k : ℕ) := ⟨_, rfl⟩
  rw [← hm] at hβ ⊢
  cases m with
  | zero =>
    have e : (betaAux c n 0).2 = 0 := rfl
    rw [e]
    exact div_nonneg hl.le hβ.le
  | succ m =>
    have hs := betaAux_snd_pos c n hθ0 hD m
    have e : beta c n (m + 1) = c.eta * lamN c n * ((betaAux c n (m + 1)).2)⁻¹ := rfl
    rw [e, le_div_iff₀ (mul_pos hθ0 (inv_pos.2 hs))]
    have h1 : (betaAux c n (m + 1)).2 * (c.eta * lamN c n * ((betaAux c n (m + 1)).2)⁻¹) =
        c.eta * lamN c n := by
      field_simp
    rw [h1]
    have h2 : c.eta * lamN c n ≤ 1 * lamN c n := mul_le_mul_of_nonneg_right hη1 hl.le
    linarith

/-! ## The degrees -/

lemma sum_inv_sq_Icc (N : ℕ) : ∑ q ∈ Finset.Icc 2 (N + 1), 1 / (q : ℝ) ^ 2 ≤ 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : Finset.Icc 2 (N + 1 + 1) = insert (N + 1 + 1) (Finset.Icc 2 (N + 1)) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h2 : (N + 1 + 1) ∉ Finset.Icc 2 (N + 1) := by
      simp
    rw [h1, Finset.sum_insert h2]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h3 : 1 / (((N + 1 + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast at ih h3 ⊢
    linarith

/-- `Σ_{p ∈ 𝒫} p^{-2} ≤ 1`. -/
lemma sum_inv_sq_deg (n : ℕ) : ∑ p : Deg n, 1 / (p.1 : ℝ) ^ 2 ≤ 1 := by
  have h1 : ∑ p : Deg n, 1 / (p.1 : ℝ) ^ 2 = ∑ q ∈ degs n, 1 / (q : ℝ) ^ 2 :=
    Finset.sum_coe_sort (degs n) (fun q : ℕ => 1 / (q : ℝ) ^ 2)
  have hsub : degs n ⊆ Finset.Icc 2 (PP n + 1) := by
    intro q hq
    unfold degs at hq
    rw [Finset.mem_filter, Finset.mem_range] at hq
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have h2 : ∑ q ∈ degs n, 1 / (q : ℝ) ^ 2 ≤ ∑ q ∈ Finset.Icc 2 (PP n + 1), 1 / (q : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => div_nonneg zero_le_one (sq_nonneg _)
  have h3 := sum_inv_sq_Icc (PP n)
  have h4 : (0 : ℝ) ≤ 1 / ((PP n : ℝ) + 1) :=
    div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  rw [h1]
  linarith

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Prop42.GateLine ====================

section

/-!
# The gates along the curve (the bounds (25))

Zhou, Suzuki, arXiv:2611.05813, proof of Proposition 4.2 (2), (25) (pp. 28–29):
`√n ‖grad G_i‖ ≤ D_i/β_i` and `n ‖Hess G_i‖ ≤ (D_i/β_i)²` once `C_g` is large.

Write `U = P^5 S_k³ b ℓ / ε_g`, so that `D_k = C_g L U` with `L = √log(2P)`, and
`Λ = D_k / (C_g β_k) = L U / β_k`. With `z_p = (H_{k,p}/(n a²) + β_k)/(ε_g β_k)` and
`1/(n a_{k,p}²) = p⁸ S_k⁴ b ℓ / n`, the bounds (24) give
`|z_p'| ≤ κ₁ ν U / β_k` and `|z_p''| ≤ κ₂ ν² (P S_k) U / β_k`; then
`|M'| ≤ κ₁ Λ ν` and `|M''| ≤ (κ₂ + 16 κ₁²) Λ² ν²` for `M = τ^{-1} log Σ_p 2 cosh(τ z_p)`,
because `τ = 8 L²`. Fact 5 for `g(M)` and for the radial factors gives the parameter
`(c₀ + 1 + K_g) Λ ν ≤ (D_k/β_k) ν` for the gate, when `C_g ≥ c₀ + 1 + K_g`.
-/

open scoped RealInnerProductSpace Topology

namespace SampQueryLB.Dev.Prop42

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## The constants -/

/-- `κ₁ = C_f (c₀ + 6)`. -/
noncomputable def kap1 (Cf c0 : ℝ) : ℝ := Cf * (c0 + 6)

/-- `κ₂ = C_f (c₀ + 6)²`. -/
noncomputable def kap2 (Cf c0 : ℝ) : ℝ := Cf * (c0 + 6) ^ 2

/-- `K_g = c₀ κ₁ + c₀ (17 κ₁² + κ₂) + 1`. -/
noncomputable def Kg (Cf c0 : ℝ) : ℝ :=
  c0 * kap1 Cf c0 + c0 * (17 * kap1 Cf c0 ^ 2 + kap2 Cf c0) + 1

lemma kap1_nonneg {Cf c0 : ℝ} (hCf : 0 ≤ Cf) (hc0 : 0 ≤ c0) : 0 ≤ kap1 Cf c0 :=
  mul_nonneg hCf (by linarith)

lemma kap2_nonneg {Cf : ℝ} (hCf : 0 ≤ Cf) (c0 : ℝ) : 0 ≤ kap2 Cf c0 :=
  mul_nonneg hCf (sq_nonneg _)

lemma one_le_Kg {Cf c0 : ℝ} (hCf : 0 ≤ Cf) (hc0 : 0 ≤ c0) : 1 ≤ Kg Cf c0 := by
  unfold Kg
  have h1 := kap1_nonneg hCf hc0
  have h2 := kap2_nonneg hCf c0
  have h3 : 0 ≤ c0 * kap1 Cf c0 := mul_nonneg hc0 h1
  have h4 : 0 ≤ c0 * (17 * kap1 Cf c0 ^ 2 + kap2 Cf c0) :=
    mul_nonneg hc0 (by
      have h5 := sq_nonneg (kap1 Cf c0)
      linarith)
  linarith

/-! ## The parameters of level `k` -/

/-- `U = P^5 S_k³ (b ℓ) / ε_g`. -/
noncomputable def Upar (n : ℕ) (k : Lvl n) : ℝ :=
  (PP n : ℝ) ^ 5 * (S n k : ℝ) ^ 3 *
    (((hh n - k + 1 : ℕ) : ℝ) * Real.log (2 * (PP n : ℝ) * S n k)) / epsG

/-- `L = √log(2P)`. -/
noncomputable def Lpar (n : ℕ) : ℝ := Real.sqrt (Real.log (2 * (PP n : ℝ)))

lemma S_cast (n : ℕ) (k : Lvl n) :
    (S n k : ℝ) = ∑ l ∈ Finset.range (hh n - k + 1), (KK n : ℝ) ^ l := by
  unfold S
  push_cast
  rfl

lemma one_le_S (n : ℕ) (k : Lvl n) : (1 : ℝ) ≤ (S n k : ℝ) := by exact_mod_cast S_pos n k

lemma one_le_bpar (n : ℕ) (k : Lvl n) : (1 : ℝ) ≤ ((hh n - k + 1 : ℕ) : ℝ) := by
  have h : 1 ≤ hh n - k + 1 := by omega
  exact_mod_cast h

lemma one_le_log_PS (n : ℕ) (k : Lvl n) : 1 ≤ Real.log (2 * (PP n : ℝ) * S n k) := by
  have hP7 := seven_le_PP n
  have hS1 := one_le_S n k
  have h1 : (7 : ℝ) * 1 ≤ (PP n : ℝ) * S n k := mul_le_mul hP7 hS1 (by norm_num) (by linarith)
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  linarith

lemma one_le_Lpar (n : ℕ) : 1 ≤ Lpar n := by
  have hP7 := seven_le_PP n
  have h1 : 1 ≤ Real.log (2 * (PP n : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h := Real.exp_one_lt_d9
    linarith
  unfold Lpar
  have h2 : Real.sqrt 1 ≤ Real.sqrt (Real.log (2 * (PP n : ℝ))) := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_one] at h2

lemma tau_eq (n : ℕ) : tau n = 8 * Lpar n ^ 2 := by
  have hP7 := seven_le_PP n
  unfold tau Lpar
  rw [Real.sq_sqrt (Real.log_nonneg (by linarith))]

lemma DD_eq (c : Consts) (n : ℕ) (k : Lvl n) : DD c n k = c.Cg * Lpar n * Upar n k := by
  have h : DD c n k = c.Cg * (PP n : ℝ) ^ 5 * ((hh n - k + 1 : ℕ) : ℝ) *
      Real.sqrt (Real.log (2 * PP n)) / epsG * (S n k : ℝ) ^ 3 *
        Real.log (2 * PP n * S n k) := by
    rw [S_cast]
    rfl
  rw [h]
  unfold Lpar Upar
  ring

lemma Upar_facts (n : ℕ) (k : Lvl n) :
    (PP n : ℝ) * S n k ≤ Upar n k ∧ ((hh n - k + 1 : ℕ) : ℝ) ≤ Upar n k := by
  have hP7 := seven_le_PP n
  have hP1 : (1 : ℝ) ≤ (PP n : ℝ) := by linarith
  have hS1 := one_le_S n k
  have hb1 := one_le_bpar n k
  have hl1 := one_le_log_PS n k
  obtain ⟨Pr, hPr⟩ : ∃ Pr : ℝ, Pr = (PP n : ℝ) := ⟨_, rfl⟩
  obtain ⟨Sr, hSr⟩ : ∃ Sr : ℝ, Sr = (S n k : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ((hh n - k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log (2 * (PP n : ℝ) * S n k) := ⟨_, rfl⟩
  have hU : Upar n k = 100 * (Pr ^ 5 * Sr ^ 3 * (b * l)) := by
    unfold Upar epsG
    rw [hPr, hSr, hb, hl]
    ring
  rw [← hPr] at hP1
  rw [← hSr] at hS1
  rw [← hb] at hb1
  rw [← hl] at hl1
  rw [hU, ← hPr, ← hSr, ← hb]
  have hP5 : Pr ≤ Pr ^ 5 := by
    have h1 : (1 : ℝ) ≤ Pr ^ 4 := one_le_pow₀ hP1
    calc Pr = Pr * 1 := (mul_one _).symm
      _ ≤ Pr * Pr ^ 4 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Pr ^ 5 := by ring
  have hS3 : Sr ≤ Sr ^ 3 := by
    have h1 : (1 : ℝ) ≤ Sr ^ 2 := one_le_pow₀ hS1
    calc Sr = Sr * 1 := (mul_one _).symm
      _ ≤ Sr * Sr ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Sr ^ 3 := by ring
  have hbl : b ≤ b * l := le_mul_of_one_le_right (by linarith) hl1
  have hPS : Pr * Sr ≤ Pr ^ 5 * Sr ^ 3 := mul_le_mul hP5 hS3 (by linarith) (by positivity)
  have hPS1 : (1 : ℝ) ≤ Pr ^ 5 * Sr ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ hS1)
  have hbl1 : (1 : ℝ) ≤ b * l := one_le_mul_of_one_le_of_one_le hb1 hl1
  have hpos : (0 : ℝ) ≤ Pr ^ 5 * Sr ^ 3 * (b * l) :=
    mul_nonneg (by linarith) (by linarith)
  constructor
  · have h2 : Pr * Sr * 1 ≤ Pr ^ 5 * Sr ^ 3 * (b * l) :=
      mul_le_mul hPS hbl1 zero_le_one (by positivity)
    linarith
  · have h2 : 1 * b ≤ Pr ^ 5 * Sr ^ 3 * (b * l) :=
      mul_le_mul hPS1 hbl (by linarith) (by linarith)
    linarith

lemma inv_n_aa_sq (hn : 1 ≤ n) (k : Lvl n) (p : Deg n) :
    1 / ((n : ℝ) * aa n k p ^ 2) = (p.1 : ℝ) ^ 8 * (S n k : ℝ) ^ 4 *
      (((hh n - k + 1 : ℕ) : ℝ) * Real.log (2 * (PP n : ℝ) * S n k)) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS1 := one_le_S n k
  have hb1 := one_le_bpar n k
  have hl1 := one_le_log_PS n k
  have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by
    have h := four_le_deg p
    exact_mod_cast (by omega : 1 ≤ p.1)
  have hbl : 0 < ((hh n - k + 1 : ℕ) : ℝ) * Real.log (2 * (PP n : ℝ) * S n k) :=
    mul_pos (by linarith) (by linarith)
  have haa : aa n k p ^ 2 = 1 / ((p.1 : ℝ) ^ 8 * (S n k : ℝ) ^ 4 *
      (((hh n - k + 1 : ℕ) : ℝ) * Real.log (2 * (PP n : ℝ) * S n k))) := by
    unfold aa
    rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hbl.le]
    congr 1
    ring
  rw [haa]
  have hp0 : (p.1 : ℝ) ≠ 0 := by linarith
  have hS0 : (S n k : ℝ) ≠ 0 := by linarith
  field_simp

/-! ## The radial factors and the energies along the curve -/

/-- A radial factor `ρ((R_j + α_j t)/√n)` along the curve. -/
lemma F5_radial {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hb : ∀ r, |ρ r| ≤ 1) {c0 : ℝ}
    (hd : ∀ r, |deriv ρ r| ≤ c0 ∧ |deriv (deriv ρ) r| ≤ c0) (hn : 1 ≤ n)
    (x v : Point (dn n)) (j : Lvl n) :
    F5 (fun t : ℝ => ρ ((‖blk x j‖ + cA x v j * t) / Real.sqrt n))
      ((c0 + 1) * (‖v‖ / Real.sqrt n)) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hc0 : 0 ≤ c0 := (abs_nonneg _).trans (hd 0).1
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = ‖v‖ / Real.sqrt n := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := by
    rw [hν]
    exact div_nonneg (norm_nonneg _) hs.le
  rw [← hν]
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (‖blk x j‖ + cA x v j * t) / Real.sqrt n)
      (cA x v j / Real.sqrt n) t := fun t => (hasDerivAt_affine _ _ t).div_const _
  have hfun : deriv (fun t : ℝ => (‖blk x j‖ + cA x v j * t) / Real.sqrt n) =
      fun _ => cA x v j / Real.sqrt n := funext fun t => (hder t).deriv
  have hc2 : ContDiff ℝ 2 (fun t : ℝ => (‖blk x j‖ + cA x v j * t) / Real.sqrt n) := by
    fun_prop
  refine F5.comp hρ hc2 (c := c0) (a1 := ν) (a2 := 0) hb (fun r => (hd r).1)
    (fun r => (hd r).2) ?_ ?_ ?_ ?_
  · rw [hfun, abs_div, abs_of_pos hs, hν]
    exact div_le_div_of_nonneg_right (abs_cA_le x v j) hs.le
  · rw [hfun, deriv_const, abs_zero]
  · linarith [mul_nonneg hc0 hν0]
  · have e : ((c0 + 1) * ν) ^ 2 =
        c0 * ν ^ 2 + c0 * 0 + (c0 ^ 2 * ν ^ 2 + c0 * ν ^ 2 + ν ^ 2) := by ring
    have h1 := mul_nonneg (sq_nonneg c0) (sq_nonneg ν)
    have h2 := mul_nonneg hc0 (sq_nonneg ν)
    have h3 := sq_nonneg ν
    rw [e]
    linarith

lemma zarith1 {κ nn ν q S G ε β P : ℝ} (hκ : 0 ≤ κ) (hnn : 0 < nn) (hν : 0 ≤ ν) (hq : 1 ≤ q)
    (hqP : q ≤ P) (hS : 1 ≤ S) (hG : 0 ≤ G) (hε : 0 < ε) (hβ : 0 < β) :
    1 / (ε * β) * (κ * nn * ν / (q ^ 3 * S) * (q ^ 8 * S ^ 4 * G / nn)) ≤
      κ * ν * (P ^ 5 * S ^ 3 * G / ε) / β := by
  have hq0 : 0 < q := by linarith
  have hS0 : 0 < S := by linarith
  have e : κ * nn * ν / (q ^ 3 * S) * (q ^ 8 * S ^ 4 * G / nn) = κ * ν * (q ^ 5 * S ^ 3 * G) := by
    rw [div_mul_div_comm, div_eq_iff (by positivity)]
    ring
  have h5 : q ^ 5 ≤ P ^ 5 := pow_le_pow_left₀ hq0.le hqP 5
  have h6 : κ * ν * (q ^ 5 * S ^ 3 * G) ≤ κ * ν * (P ^ 5 * S ^ 3 * G) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h5 (by positivity)) hG) (mul_nonneg hκ hν)
  have e2 : κ * ν * (P ^ 5 * S ^ 3 * G / ε) / β = 1 / (ε * β) * (κ * ν * (P ^ 5 * S ^ 3 * G)) := by
    ring
  rw [e, e2]
  exact mul_le_mul_of_nonneg_left h6 (by positivity)

lemma zarith2 {κ nn ν q S G ε β P : ℝ} (hκ : 0 ≤ κ) (hnn : 0 < nn) (hq : 1 ≤ q)
    (hqP : q ≤ P) (hS : 1 ≤ S) (hG : 0 ≤ G) (hε : 0 < ε) (hβ : 0 < β) :
    1 / (ε * β) * (κ * nn * ν ^ 2 / q ^ 2 * (q ^ 8 * S ^ 4 * G / nn)) ≤
      κ * ν ^ 2 * (P * S) * (P ^ 5 * S ^ 3 * G / ε) / β := by
  have hq0 : 0 < q := by linarith
  have hS0 : 0 < S := by linarith
  have e : κ * nn * ν ^ 2 / q ^ 2 * (q ^ 8 * S ^ 4 * G / nn) =
      κ * ν ^ 2 * (q ^ 6 * S ^ 4 * G) := by
    rw [div_mul_div_comm, div_eq_iff (by positivity)]
    ring
  have h6' : q ^ 6 ≤ P ^ 6 := pow_le_pow_left₀ hq0.le hqP 6
  have h6 : κ * ν ^ 2 * (q ^ 6 * S ^ 4 * G) ≤ κ * ν ^ 2 * (P ^ 6 * S ^ 4 * G) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h6' (by positivity)) hG) (mul_nonneg hκ (sq_nonneg ν))
  have e2 : κ * ν ^ 2 * (P * S) * (P ^ 5 * S ^ 3 * G / ε) / β =
      1 / (ε * β) * (κ * ν ^ 2 * (P ^ 6 * S ^ 4 * G)) := by ring
  rw [e, e2]
  exact mul_le_mul_of_nonneg_left h6 (by positivity)

/-- The scaled energies `z_p` along the curve: smoothness and the bounds on their first two
derivatives at `t = 0`. -/
lemma z_bounds (hn : 1 ≤ n) (c : Consts) (hCf : 0 < c.Cf) {c0 : ℝ}
    (hχ : ∀ r, |deriv chiCut r| ≤ c0 ∧ |deriv (deriv chiCut) r| ≤ c0) {Ξ : Coef n}
    (hΞ : Ξ ∈ Eadm c n) (x v : Point (dn n)) (k : Lvl n) (p : Deg n) {β : ℝ} (hβ : 0 < β) :
    ContDiff ℝ 2 (fun t : ℝ => 1 / (epsG * β) * (energy Ξ k p (gam x v t) + β)) ∧
      |deriv (fun t : ℝ => 1 / (epsG * β) * (energy Ξ k p (gam x v t) + β)) 0| ≤
        kap1 c.Cf c0 * (‖v‖ / Real.sqrt n) * Upar n k / β ∧
      |deriv (deriv fun t : ℝ => 1 / (epsG * β) * (energy Ξ k p (gam x v t) + β)) 0| ≤
        kap2 c.Cf c0 * (‖v‖ / Real.sqrt n) ^ 2 * ((PP n : ℝ) * S n k) * Upar n k / β := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : 0 ≤ c0 := (abs_nonneg _).trans (hχ 0).1
  have hε : (0 : ℝ) < epsG := by
    unfold epsG
    norm_num
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = ‖v‖ / Real.sqrt n := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := by
    rw [hν]
    exact div_nonneg (norm_nonneg _) hs.le
  rw [← hν]
  obtain ⟨h, hhd⟩ : ∃ h : ℝ → ℝ, h = fun t => fieldp Ξ k p (gam x v t) := ⟨_, rfl⟩
  have hh2 : ContDiff ℝ 2 h := by
    rw [hhd]
    exact contDiff_two_fieldp_gam Ξ k p x v
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 1 / ((n : ℝ) * aa n k p ^ 2) := ⟨_, rfl⟩
  have hzfun : (fun t : ℝ => 1 / (epsG * β) * (energy Ξ k p (gam x v t) + β)) =
      fun t : ℝ => 1 / (epsG * β) * (h t * Y + β) := by
    funext t
    rw [hhd, hY]
    show 1 / (epsG * β) * (fieldp Ξ k p (gam x v t) / ((n : ℝ) * aa n k p ^ 2) + β) = _
    rw [div_eq_mul_one_div (fieldp Ξ k p (gam x v t))]
  rw [hzfun]
  have hd1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 / (epsG * β) * (h t * Y + β))
      (1 / (epsG * β) * (deriv h t * Y)) t := fun t =>
    (((hasDerivAt_c2 hh2 t).mul_const Y).add_const β).const_mul _
  have hfun1 : deriv (fun t : ℝ => 1 / (epsG * β) * (h t * Y + β)) =
      fun t => 1 / (epsG * β) * (deriv h t * Y) := funext fun t => (hd1 t).deriv
  have hd2 : HasDerivAt (fun t : ℝ => 1 / (epsG * β) * (deriv h t * Y))
      (1 / (epsG * β) * (deriv (deriv h) 0 * Y)) 0 :=
    ((hasDerivAt_deriv_c2 hh2 0).mul_const Y).const_mul _
  obtain ⟨b1, b2⟩ := fieldp_gam_bounds hn c hCf hχ hΞ x v k p
  rw [← hhd, ← hν] at b1 b2
  have hYeq := inv_n_aa_sq hn k p
  rw [← hY] at hYeq
  have hY0 : 0 ≤ Y := by
    rw [hYeq]
    have h1 := one_le_bpar n k
    have h2 := one_le_log_PS n k
    have h3 : 0 ≤ ((hh n - k + 1 : ℕ) : ℝ) * Real.log (2 * (PP n : ℝ) * S n k) :=
      mul_nonneg (by linarith) (by linarith)
    positivity
  have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by
    have h := four_le_deg p
    exact_mod_cast (by omega : 1 ≤ p.1)
  have hpP : (p.1 : ℝ) ≤ (PP n : ℝ) := by exact_mod_cast (deg_bounds p).2
  have hG : 0 ≤ ((hh n - k + 1 : ℕ) : ℝ) * Real.log (2 * (PP n : ℝ) * S n k) := by
    have h1 := one_le_bpar n k
    have h2 := one_le_log_PS n k
    exact mul_nonneg (by linarith) (by linarith)
  have hpre : 0 ≤ 1 / (epsG * β) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · exact contDiff_const.mul ((hh2.mul contDiff_const).add contDiff_const)
  · rw [hfun1]
    show |1 / (epsG * β) * (deriv h 0 * Y)| ≤ _
    rw [abs_mul, abs_of_nonneg hpre, abs_mul, abs_of_nonneg hY0]
    have h1 : 1 / (epsG * β) * (|deriv h 0| * Y) ≤ 1 / (epsG * β) *
        (c.Cf * (c0 + 6) * n * ν / ((p.1 : ℝ) ^ 3 * S n k) * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b1 hY0) hpre
    have h2 := zarith1 (κ := kap1 c.Cf c0) (nn := (n : ℝ)) (ν := ν) (q := (p.1 : ℝ))
      (S := (S n k : ℝ)) (G := ((hh n - k + 1 : ℕ) : ℝ) * Real.log (2 * (PP n : ℝ) * S n k))
      (ε := epsG) (β := β) (P := (PP n : ℝ)) (kap1_nonneg hCf.le hc0) hn0 hν0 hp1 hpP
      (one_le_S n k) hG hε hβ
    rw [← hYeq] at h2
    unfold kap1 at h2 ⊢
    unfold Upar
    exact h1.trans h2
  · rw [hfun1, hd2.deriv, abs_mul, abs_of_nonneg hpre, abs_mul, abs_of_nonneg hY0]
    have h1 : 1 / (epsG * β) * (|deriv (deriv h) 0| * Y) ≤ 1 / (epsG * β) *
        (c.Cf * (c0 + 6) ^ 2 * n * ν ^ 2 / (p.1 : ℝ) ^ 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b2 hY0) hpre
    have h2 := zarith2 (κ := kap2 c.Cf c0) (nn := (n : ℝ)) (ν := ν) (q := (p.1 : ℝ))
      (S := (S n k : ℝ)) (G := ((hh n - k + 1 : ℕ) : ℝ) * Real.log (2 * (PP n : ℝ) * S n k))
      (ε := epsG) (β := β) (P := (PP n : ℝ)) (kap2_nonneg hCf.le c0) hn0 hp1 hpP
      (one_le_S n k) hG hε hβ
    rw [← hYeq] at h2
    unfold kap2 at h2 ⊢
    unfold Upar
    exact h1.trans h2

/-! ## The gate along the curve -/

lemma contDiff_two_gate_gam (c : Consts) (Ξ : Coef n) (k : Lvl n) (x v : Point (dn n)) :
    ContDiff ℝ 2 (fun t => gate c Ξ k (gam x v t)) := by
  have h := (contDiff_gate_joint c k).comp ((contDiff_prodMk_right Ξ).comp (contDiff_gam x v))
  exact contDiff_two_of_infty h

lemma gate_gam_eventually_zero (hn : 1 ≤ n) (c : Consts) (Ξ : Coef n) (k : Lvl n)
    (x v : Point (dn n)) {j : Lvl n} (hj : k ≤ j)
    (hsmall : ¬ 0.6 * Real.sqrt n ≤ ‖blk x j‖) :
    (fun t => gate c Ξ k (gam x v t)) =ᶠ[nhds 0] fun _ => 0 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  filter_upwards [eventually_small_block hn x v hsmall] with t ht
  have hJ0 : Jcut (‖blk (gam x v t) j‖ / Real.sqrt n) = 0 := by
    refine Jcut_of_le ?_
    rw [div_le_iff₀ hs]
    linarith
  rw [gate_eq, Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) hJ0, zero_mul]

lemma gate_gam_eventually_big (hn : 1 ≤ n) (c : Consts) (Ξ : Coef n) (k : Lvl n)
    (x v : Point (dn n)) (hbig : ∀ j : Lvl n, k ≤ j → 0.6 * Real.sqrt n ≤ ‖blk x j‖) :
    (fun t => gate c Ξ k (gam x v t)) =ᶠ[nhds 0] fun t =>
      (∏ j ∈ Finset.univ.filter (fun j : Lvl n => k ≤ j),
          Jcut ((‖blk x j‖ + cA x v j * t) / Real.sqrt n)) *
        gCut ((1 / tau n) * Real.log (∑ p : Deg n, 2 * Real.cosh (tau n *
          (1 / (epsG * beta c n k) * (energy Ξ k p (gam x v t) + beta c n k))))) := by
  filter_upwards [eventually_big_pos hn x v k hbig] with t ht
  have hJ' : (∏ j ∈ Finset.univ.filter (fun j : Lvl n => k ≤ j),
        Jcut (‖blk (gam x v t) j‖ / Real.sqrt n)) =
      ∏ j ∈ Finset.univ.filter (fun j : Lvl n => k ≤ j),
        Jcut ((‖blk x j‖ + cA x v j * t) / Real.sqrt n) :=
    Finset.prod_congr rfl fun j hj => by
      have hj' : k ≤ j := (Finset.mem_filter.1 hj).2
      rw [norm_blk_gam_big hn (hbig j hj') v (ht j hj')]
  have hS : coshSum c Ξ k (gam x v t) = ∑ p : Deg n, 2 * Real.cosh (tau n *
      (1 / (epsG * beta c n k) * (energy Ξ k p (gam x v t) + beta c n k))) := by
    unfold coshSum
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 2
    ring
  rw [gate_eq, hJ', hS]

/-- `Λ = L U / β_k = D_k / (C_g β_k)`. -/
noncomputable def Lam (c : Consts) (n : ℕ) (k : Lvl n) : ℝ :=
  Lpar n * Upar n k / beta c n k

lemma Lam_facts (c : Consts) (hCg1 : 1 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hlam : 0 < c.lam) (hlam1 : c.lam ≤ 1 / 2) (n : ℕ) (k : Lvl n) :
    DD c n k / beta c n k = c.Cg * Lam c n k ∧ Upar n k / beta c n k ≤ Lam c n k ∧
      Upar n k ≤ Lam c n k ∧ 0 ≤ Lam c n k ∧ 1 ≤ Upar n k := by
  have hβ : 0 < beta c n k := Gate.beta_pos c hCg1 hη hlam n k
  have hβ1 : beta c n k ≤ 1 :=
    (beta_le_lamN c hCg1 hη hη1 hlam hlam1 n k).trans ((lamN_le_half c hlam1 n).trans (by norm_num))
  have hL1 := one_le_Lpar n
  obtain ⟨_, hbU⟩ := Upar_facts n k
  have hU1 : 1 ≤ Upar n k := (one_le_bpar n k).trans hbU
  have hUβ : Upar n k ≤ Upar n k / beta c n k := by
    rw [le_div_iff₀ hβ]
    calc Upar n k * beta c n k ≤ Upar n k * 1 := mul_le_mul_of_nonneg_left hβ1 (by linarith)
      _ = Upar n k := mul_one _
  have hUβΛ : Upar n k / beta c n k ≤ Lam c n k := by
    unfold Lam
    refine div_le_div_of_nonneg_right ?_ hβ.le
    calc Upar n k = 1 * Upar n k := (one_mul _).symm
      _ ≤ Lpar n * Upar n k := mul_le_mul_of_nonneg_right hL1 (by linarith)
  refine ⟨?_, hUβΛ, hUβ.trans hUβΛ, by linarith [hUβ.trans hUβΛ], hU1⟩
  rw [DD_eq]
  unfold Lam
  ring

/-- The outer factor `g(M_k)` of the gate along the curve has parameter `K_g Λ ν`. -/
lemma gM_F5 (hn : 1 ≤ n) (c : Consts) (hCf : 0 < c.Cf) {c0 : ℝ}
    (hχ : ∀ r, |deriv chiCut r| ≤ c0 ∧ |deriv (deriv chiCut) r| ≤ c0)
    (hg : ∀ r, |deriv gCut r| ≤ c0 ∧ |deriv (deriv gCut) r| ≤ c0)
    (hCg1 : 1 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hlam : 0 < c.lam) (hlam1 : c.lam ≤ 1 / 2) {Ξ : Coef n} (hΞ : Ξ ∈ Eadm c n)
    (x v : Point (dn n)) (k : Lvl n) :
    F5 (fun t : ℝ => gCut ((1 / tau n) * Real.log (∑ p : Deg n, 2 * Real.cosh (tau n *
        (1 / (epsG * beta c n k) * (energy Ξ k p (gam x v t) + beta c n k))))))
      (Kg c.Cf c0 * Lam c n k * (‖v‖ / Real.sqrt n)) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hc0 : 0 ≤ c0 := (abs_nonneg _).trans (hχ 0).1
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = ‖v‖ / Real.sqrt n := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := by
    rw [hν]
    exact div_nonneg (norm_nonneg _) hs.le
  rw [← hν]
  have hβ : 0 < beta c n k := Gate.beta_pos c hCg1 hη hlam n k
  obtain ⟨_, hUβΛ, hUΛ, hΛ0, hU1⟩ := Lam_facts c hCg1 hη hη1 hlam hlam1 n k
  obtain ⟨hPSU, _⟩ := Upar_facts n k
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = Upar n k := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Lam c n k := ⟨_, rfl⟩
  rw [← hU, ← hΛ] at hUβΛ hUΛ
  rw [← hΛ] at hΛ0
  rw [← hU] at hU1 hPSU
  rw [← hΛ]
  obtain ⟨κ1, hκ1⟩ : ∃ κ1 : ℝ, κ1 = kap1 c.Cf c0 := ⟨_, rfl⟩
  obtain ⟨κ2, hκ2⟩ : ∃ κ2 : ℝ, κ2 = kap2 c.Cf c0 := ⟨_, rfl⟩
  have hκ10 : 0 ≤ κ1 := by
    rw [hκ1]
    exact kap1_nonneg hCf.le hc0
  have hκ20 : 0 ≤ κ2 := by
    rw [hκ2]
    exact kap2_nonneg hCf.le c0
  have hz := fun p : Deg n => z_bounds hn c hCf hχ hΞ x v k p hβ
  have hz1 : ∀ p : Deg n, |deriv (fun t : ℝ => 1 / (epsG * beta c n k) *
      (energy Ξ k p (gam x v t) + beta c n k)) 0| ≤ κ1 * ν * U / beta c n k := fun p => by
    have h := (hz p).2.1
    rw [← hν, ← hU, ← hκ1] at h
    exact h
  have hz2 : ∀ p : Deg n, |deriv (deriv fun t : ℝ => 1 / (epsG * beta c n k) *
      (energy Ξ k p (gam x v t) + beta c n k)) 0| ≤
      κ2 * ν ^ 2 * ((PP n : ℝ) * S n k) * U / beta c n k := fun p => by
    have h := (hz p).2.2
    rw [← hν, ← hU, ← hκ2] at h
    exact h
  obtain ⟨hMc, hM1, hM2⟩ := logsumcosh_bounds (tau_pos n)
    (fun (p : Deg n) (t : ℝ) => 1 / (epsG * beta c n k) *
      (energy Ξ k p (gam x v t) + beta c n k)) (fun p => (hz p).1) hz1 hz2
  have hM1' : |deriv (fun t : ℝ => (1 / tau n) * Real.log (∑ p : Deg n, 2 * Real.cosh (tau n *
      (1 / (epsG * beta c n k) * (energy Ξ k p (gam x v t) + beta c n k))))) 0| ≤
      κ1 * Λ * ν := by
    refine hM1.trans ?_
    have e : κ1 * ν * U / beta c n k = κ1 * ν * (U / beta c n k) := by ring
    have e' : κ1 * Λ * ν = κ1 * ν * Λ := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left hUβΛ (mul_nonneg hκ10 hν0)
  have hM2' : |deriv (deriv fun t : ℝ => (1 / tau n) * Real.log (∑ p : Deg n,
      2 * Real.cosh (tau n * (1 / (epsG * beta c n k) *
        (energy Ξ k p (gam x v t) + beta c n k))))) 0| ≤
      (κ2 + 16 * κ1 ^ 2) * Λ ^ 2 * ν ^ 2 := by
    refine hM2.trans ?_
    have e1 : 2 * tau n * (κ1 * ν * U / beta c n k) ^ 2 = 16 * κ1 ^ 2 * Λ ^ 2 * ν ^ 2 := by
      rw [tau_eq, hΛ, hU]
      unfold Lam
      ring
    have h1 : (PP n : ℝ) * S n k * (U / beta c n k) ≤ Λ * Λ :=
      mul_le_mul (hPSU.trans hUΛ) hUβΛ (div_nonneg (by linarith) hβ.le) hΛ0
    have e2 : κ2 * ν ^ 2 * ((PP n : ℝ) * S n k) * U / beta c n k =
        κ2 * ν ^ 2 * ((PP n : ℝ) * S n k * (U / beta c n k)) := by ring
    have h2 : κ2 * ν ^ 2 * ((PP n : ℝ) * S n k * (U / beta c n k)) ≤ κ2 * ν ^ 2 * (Λ * Λ) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ20 (sq_nonneg ν))
    have e3 : (κ2 + 16 * κ1 ^ 2) * Λ ^ 2 * ν ^ 2 =
        κ2 * ν ^ 2 * (Λ * Λ) + 16 * κ1 ^ 2 * Λ ^ 2 * ν ^ 2 := by ring
    rw [e1, e2, e3]
    linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Λ * ν := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact mul_nonneg hΛ0 hν0
  have hKg1 := one_le_Kg hCf.le hc0
  have hKga : c0 * κ1 ≤ Kg c.Cf c0 := by
    unfold Kg
    rw [← hκ1, ← hκ2]
    have h1 : 0 ≤ c0 * (17 * κ1 ^ 2 + κ2) := mul_nonneg hc0 (by positivity)
    linarith
  have hKgb : c0 * (17 * κ1 ^ 2 + κ2) ≤ Kg c.Cf c0 ^ 2 := by
    have h1 : c0 * (17 * κ1 ^ 2 + κ2) ≤ Kg c.Cf c0 := by
      unfold Kg
      rw [← hκ1, ← hκ2]
      have h2 : 0 ≤ c0 * κ1 := mul_nonneg hc0 hκ10
      linarith
    have h3 : Kg c.Cf c0 ≤ Kg c.Cf c0 ^ 2 := by
      calc Kg c.Cf c0 = Kg c.Cf c0 * 1 := (mul_one _).symm
        _ ≤ Kg c.Cf c0 * Kg c.Cf c0 := mul_le_mul_of_nonneg_left hKg1 (by linarith)
        _ = Kg c.Cf c0 ^ 2 := (sq _).symm
    linarith
  refine F5.comp (contDiff_two_of_infty contDiff_gCut) hMc (c := c0)
    (fun r => abs_le.2 ⟨by linarith [gCut_nonneg r], gCut_le_one r⟩)
    (fun r => (hg r).1) (fun r => (hg r).2) hM1' hM2' ?_ ?_
  · have e : c0 * (κ1 * Λ * ν) = c0 * κ1 * w := by
      rw [hw]
      ring
    have e' : Kg c.Cf c0 * Λ * ν = Kg c.Cf c0 * w := by
      rw [hw]
      ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_right hKga hw0
  · have e : c0 * (κ1 * Λ * ν) ^ 2 + c0 * ((κ2 + 16 * κ1 ^ 2) * Λ ^ 2 * ν ^ 2) =
        c0 * (17 * κ1 ^ 2 + κ2) * w ^ 2 := by
      rw [hw]
      ring
    have e' : (Kg c.Cf c0 * Λ * ν) ^ 2 = Kg c.Cf c0 ^ 2 * w ^ 2 := by
      rw [hw]
      ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_right hKgb (sq_nonneg w)

/-- The radial factor of the gate along the curve. -/
lemma radialJ_F5 (hn : 1 ≤ n) {c0 : ℝ}
    (hJ : ∀ r, |deriv Jcut r| ≤ c0 ∧ |deriv (deriv Jcut) r| ≤ c0) (x v : Point (dn n))
    (k : Lvl n) :
    F5 (fun t : ℝ => ∏ j ∈ Finset.univ.filter (fun j : Lvl n => k ≤ j),
        Jcut ((‖blk x j‖ + cA x v j * t) / Real.sqrt n))
      (((hh n - k + 1 : ℕ) : ℝ) * ((c0 + 1) * (‖v‖ / Real.sqrt n))) := by
  have h1 := F5.prod (Finset.univ.filter (fun j : Lvl n => k ≤ j))
    (fun j t => Jcut ((‖blk x j‖ + cA x v j * t) / Real.sqrt n))
    (fun _ => (c0 + 1) * (‖v‖ / Real.sqrt n)) fun j _ =>
      F5_radial (contDiff_two_of_infty contDiff_Jcut)
        (fun r => abs_le.2 ⟨by linarith [Jcut_nonneg r], Jcut_le_one r⟩) hJ hn x v j
  rw [Finset.sum_const, card_levels_ge, nsmul_eq_mul] at h1
  exact h1

/-- **The bounds (25) along the curve.** For `C_g ≥ c₀ + 1 + K_g`, the gate of level `k` along the
curve has parameter `(D_k/β_k) ν` in the sense of Fact 5. -/
theorem gate_gam_F5 (hn : 1 ≤ n) (c : Consts) (hCf : 0 < c.Cf) {c0 : ℝ}
    (hχ : ∀ r, |deriv chiCut r| ≤ c0 ∧ |deriv (deriv chiCut) r| ≤ c0)
    (hJ : ∀ r, |deriv Jcut r| ≤ c0 ∧ |deriv (deriv Jcut) r| ≤ c0)
    (hg : ∀ r, |deriv gCut r| ≤ c0 ∧ |deriv (deriv gCut) r| ≤ c0)
    (hCg1 : 1 ≤ c.Cg) (hCg : c0 + 1 + Kg c.Cf c0 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hlam : 0 < c.lam) (hlam1 : c.lam ≤ 1 / 2) {Ξ : Coef n} (hΞ : Ξ ∈ Eadm c n)
    (x v : Point (dn n)) (k : Lvl n) :
    F5 (fun t => gate c Ξ k (gam x v t)) (DD c n k / beta c n k * (‖v‖ / Real.sqrt n)) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hc0 : 0 ≤ c0 := (abs_nonneg _).trans (hχ 0).1
  have hν0 : 0 ≤ ‖v‖ / Real.sqrt n := div_nonneg (norm_nonneg _) hs.le
  have hβ : 0 < beta c n k := Gate.beta_pos c hCg1 hη hlam n k
  have hD := (DD_le c hCg1 n k).1
  have hsm := contDiff_two_gate_gam c Ξ k x v
  have hpar0 : 0 ≤ DD c n k / beta c n k * (‖v‖ / Real.sqrt n) :=
    mul_nonneg (div_nonneg hD.le hβ.le) hν0
  by_cases hbig : ∀ j : Lvl n, k ≤ j → 0.6 * Real.sqrt n ≤ ‖blk x j‖
  · obtain ⟨hΛD, _, hUΛ, hΛ0, _⟩ := Lam_facts c hCg1 hη hη1 hlam hlam1 n k
    obtain ⟨_, hbU⟩ := Upar_facts n k
    have hgF := gM_F5 hn c hCf hχ hg hCg1 hη hη1 hlam hlam1 hΞ x v k
    have hRF := radialJ_F5 hn hJ x v k
    have hprod := hRF.mul hgF
    have hle : ((hh n - k + 1 : ℕ) : ℝ) * ((c0 + 1) * (‖v‖ / Real.sqrt n)) +
        Kg c.Cf c0 * Lam c n k * (‖v‖ / Real.sqrt n) ≤
        DD c n k / beta c n k * (‖v‖ / Real.sqrt n) := by
      rw [hΛD]
      have h1 : ((hh n - k + 1 : ℕ) : ℝ) * ((c0 + 1) * (‖v‖ / Real.sqrt n)) ≤
          Lam c n k * ((c0 + 1) * (‖v‖ / Real.sqrt n)) :=
        mul_le_mul_of_nonneg_right (hbU.trans hUΛ) (mul_nonneg (by linarith) hν0)
      have h2 : (c0 + 1 + Kg c.Cf c0) * (Lam c n k * (‖v‖ / Real.sqrt n)) ≤
          c.Cg * (Lam c n k * (‖v‖ / Real.sqrt n)) :=
        mul_le_mul_of_nonneg_right hCg (mul_nonneg hΛ0 hν0)
      linarith
    have hfin := hprod.mono hle
    exact F5.congr hsm (gate_gam_eventually_big hn c Ξ k x v hbig) hfin
  · obtain ⟨j, hj⟩ := not_forall.1 hbig
    obtain ⟨hkj, hsmall⟩ := Classical.not_imp.1 hj
    exact F5.of_eventually_zero hsm (gate_gam_eventually_zero hn c Ξ k x v hkj hsmall) hpar0

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Prop42.Load ====================

section

/-!
# The loads along the curve (the bound (26))

Zhou, Suzuki, arXiv:2611.05813, proof of Proposition 4.2 (2), (26) (p. 29):
`‖Hess [A_k U_k(H_k)]‖ ≤ C λ`.

Along the curve, with `ν = ‖v‖/√n`, `λ = λ_*/(h+1)²` and `r = λ/β_k ≥ 1`:

* `A_k = Π_{j<k} G_j` has parameter `Σ_{j<k} D_j/β_j · ν ≤ r ν` (Fact 5 and (18));
* `H_k = Σ_p H_{k,p}` has `|H_k'| ≤ κ₁ n ν`, `|H_k''| ≤ κ₂ n ν²`, because `Σ_p p^{-2} ≤ 1`;
* `W_k = phi(λ H_k/(n β_k))/2` has parameter `K_W r ν`, since `|phi| ≤ 2`, `|phi'| ≤ 1` and `phi''` is
  bounded;
* the load `A_k U_k(H_k) = (2 n β_k²/λ) A_k W_k` has first derivative at most
  `2 (K_W + 1) n β_k ν` and second derivative at most `2 (K_W + 1)² n λ ν²`.
-/

open scoped RealInnerProductSpace Topology

namespace SampQueryLB.Dev.Prop42

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## Sums of functions of one variable -/

lemma deriv_sum_c2 {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, ContDiff ℝ 2 (F i)) :
    deriv (fun t => ∑ i ∈ s, F i t) = fun t => ∑ i ∈ s, deriv (F i) t :=
  funext fun t => (hasDerivAt_finset_sum' s F (fun i => deriv (F i) t) t
    fun i hi => hasDerivAt_c2 (hF i hi) t).deriv

lemma d2_sum_c2 {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, ContDiff ℝ 2 (F i)) :
    deriv (deriv fun t => ∑ i ∈ s, F i t) 0 = ∑ i ∈ s, deriv (deriv (F i)) 0 := by
  rw [deriv_sum_c2 s F hF]
  exact (hasDerivAt_finset_sum' s (fun i t => deriv (F i) t)
    (fun i => deriv (deriv (F i)) 0) 0 fun i hi => hasDerivAt_deriv_c2 (hF i hi) 0).deriv

/-! ## The gate product -/

lemma contDiff_two_gateProd_gam (c : Consts) (Ξ : Coef n) (k : Lvl n) (x v : Point (dn n)) :
    ContDiff ℝ 2 (fun t => gateProd c Ξ k (gam x v t)) := by
  have h := (contDiff_gateProd_joint c k).comp
    ((contDiff_prodMk_right Ξ).comp (contDiff_gam x v))
  exact contDiff_two_of_infty h

/-- The gate product `A_k` along the curve has parameter `(λ/β_k) ν`. -/
theorem gateProd_gam_F5 (hn : 1 ≤ n) (c : Consts) (hCf : 0 < c.Cf) {c0 : ℝ}
    (hχ : ∀ r, |deriv chiCut r| ≤ c0 ∧ |deriv (deriv chiCut) r| ≤ c0)
    (hJ : ∀ r, |deriv Jcut r| ≤ c0 ∧ |deriv (deriv Jcut) r| ≤ c0)
    (hg : ∀ r, |deriv gCut r| ≤ c0 ∧ |deriv (deriv gCut) r| ≤ c0)
    (hCg1 : 1 ≤ c.Cg) (hCg : c0 + 1 + Kg c.Cf c0 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hlam : 0 < c.lam) (hlam1 : c.lam ≤ 1 / 2) {Ξ : Coef n} (hΞ : Ξ ∈ Eadm c n)
    (x v : Point (dn n)) (k : Lvl n) :
    F5 (fun t => gateProd c Ξ k (gam x v t))
      (lamN c n / beta c n k * (‖v‖ / Real.sqrt n)) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hν0 : 0 ≤ ‖v‖ / Real.sqrt n := div_nonneg (norm_nonneg _) hs.le
  have h1 := F5.prod (Finset.univ.filter (fun j : Lvl n => j < k))
    (fun j t => gate c Ξ j (gam x v t))
    (fun j => DD c n j / beta c n j * (‖v‖ / Real.sqrt n)) fun j _ =>
      gate_gam_F5 hn c hCf hχ hJ hg hCg1 hCg hη hη1 hlam hlam1 hΞ x v j
  rw [← Finset.sum_mul] at h1
  have hle := sum_gate_param_le c hCg1 hη hη1 hlam k
  exact h1.mono (mul_le_mul_of_nonneg_right hle hν0)

/-! ## The field of a level -/

lemma field_gam_bounds (hn : 1 ≤ n) (c : Consts) (hCf : 0 < c.Cf) {c0 : ℝ}
    (hχ : ∀ r, |deriv chiCut r| ≤ c0 ∧ |deriv (deriv chiCut) r| ≤ c0) {Ξ : Coef n}
    (hΞ : Ξ ∈ Eadm c n) (x v : Point (dn n)) (k : Lvl n) :
    ContDiff ℝ 2 (fun t => field Ξ k (gam x v t)) ∧
      |deriv (fun t => field Ξ k (gam x v t)) 0| ≤
        kap1 c.Cf c0 * n * (‖v‖ / Real.sqrt n) ∧
      |deriv (deriv fun t => field Ξ k (gam x v t)) 0| ≤
        kap2 c.Cf c0 * n * (‖v‖ / Real.sqrt n) ^ 2 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : 0 ≤ c0 := (abs_nonneg _).trans (hχ 0).1
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = ‖v‖ / Real.sqrt n := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := by
    rw [hν]
    exact div_nonneg (norm_nonneg _) hs.le
  rw [← hν]
  have hfun : (fun t => field Ξ k (gam x v t)) =
      fun t => ∑ p : Deg n, fieldp Ξ k p (gam x v t) := funext fun t => field_eq_sum Ξ k _
  have hc2 : ∀ p ∈ (Finset.univ : Finset (Deg n)),
      ContDiff ℝ 2 (fun t => fieldp Ξ k p (gam x v t)) := fun p _ =>
    contDiff_two_fieldp_gam Ξ k p x v
  have hb := fun p : Deg n => fieldp_gam_bounds hn c hCf hχ hΞ x v k p
  have hS1 := one_le_S n k
  have hκ1 := kap1_nonneg hCf.le hc0
  have hκ2 := kap2_nonneg hCf.le c0
  have hsum := sum_inv_sq_deg n
  have hp1 : ∀ p : Deg n, (1 : ℝ) ≤ (p.1 : ℝ) := fun p => by
    have h := four_le_deg p
    exact_mod_cast (by omega : 1 ≤ p.1)
  rw [hfun]
  refine ⟨ContDiff.sum hc2, ?_, ?_⟩
  · rw [deriv_sum_c2 _ _ hc2]
    show |∑ p : Deg n, deriv (fun t => fieldp Ξ k p (gam x v t)) 0| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ p : Deg n, |deriv (fun t => fieldp Ξ k p (gam x v t)) 0| ≤
        kap1 c.Cf c0 * n * ν * (1 / (p.1 : ℝ) ^ 2) := by
      intro p
      have h2 := (hb p).1
      rw [← hν] at h2
      refine h2.trans ?_
      have h3 : (p.1 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 3 * S n k := by
        have h4 := hp1 p
        have h5 : (1 : ℝ) ≤ (p.1 : ℝ) * S n k := one_le_mul_of_one_le_of_one_le h4 hS1
        calc (p.1 : ℝ) ^ 2 = (p.1 : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (p.1 : ℝ) ^ 2 * ((p.1 : ℝ) * S n k) := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
          _ = (p.1 : ℝ) ^ 3 * S n k := by ring
      have h6 : (0 : ℝ) < (p.1 : ℝ) ^ 2 := by
        have h4 := hp1 p
        positivity
      unfold kap1
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) h6 h3
    calc ∑ p : Deg n, |deriv (fun t => fieldp Ξ k p (gam x v t)) 0|
        ≤ ∑ p : Deg n, kap1 c.Cf c0 * n * ν * (1 / (p.1 : ℝ) ^ 2) :=
          Finset.sum_le_sum fun p _ => h1 p
      _ = kap1 c.Cf c0 * n * ν * ∑ p : Deg n, 1 / (p.1 : ℝ) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ kap1 c.Cf c0 * n * ν * 1 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = kap1 c.Cf c0 * n * ν := mul_one _
  · rw [d2_sum_c2 _ _ hc2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ p : Deg n, |deriv (deriv fun t => fieldp Ξ k p (gam x v t)) 0| ≤
        kap2 c.Cf c0 * n * ν ^ 2 * (1 / (p.1 : ℝ) ^ 2) := by
      intro p
      have h2 := (hb p).2
      rw [← hν] at h2
      refine h2.trans ?_
      unfold kap2
      rw [mul_one_div]
    calc ∑ p : Deg n, |deriv (deriv fun t => fieldp Ξ k p (gam x v t)) 0|
        ≤ ∑ p : Deg n, kap2 c.Cf c0 * n * ν ^ 2 * (1 / (p.1 : ℝ) ^ 2) :=
          Finset.sum_le_sum fun p _ => h1 p
      _ = kap2 c.Cf c0 * n * ν ^ 2 * ∑ p : Deg n, 1 / (p.1 : ℝ) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ kap2 c.Cf c0 * n * ν ^ 2 * 1 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = kap2 c.Cf c0 * n * ν ^ 2 := mul_one _

/-! ## The truncated field and the load -/

/-- `K_W = (c₀ + 1)(κ₁ + κ₁² + κ₂) + 1`. -/
noncomputable def KW (Cf c0 : ℝ) : ℝ :=
  (c0 + 1) * (kap1 Cf c0 + kap1 Cf c0 ^ 2 + kap2 Cf c0) + 1

lemma one_le_KW {Cf c0 : ℝ} (hCf : 0 ≤ Cf) (hc0 : 0 ≤ c0) : 1 ≤ KW Cf c0 := by
  unfold KW
  have h1 := kap1_nonneg hCf hc0
  have h2 := kap2_nonneg hCf c0
  have h3 : 0 ≤ (c0 + 1) * (kap1 Cf c0 + kap1 Cf c0 ^ 2 + kap2 Cf c0) :=
    mul_nonneg (by linarith) (by
      have h5 := sq_nonneg (kap1 Cf c0)
      linarith)
  linarith

/-- Half of the truncation, `phi/2`. -/
noncomputable def halfPhi (s : ℝ) : ℝ := 1 / 2 * phiTrunc s

lemma contDiff_two_halfPhi : ContDiff ℝ 2 halfPhi :=
  contDiff_const.mul (contDiff_two_of_infty contDiff_phiTrunc)

lemma abs_halfPhi_le (s : ℝ) : |halfPhi s| ≤ 1 := by
  unfold halfPhi
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [abs_phiTrunc_le s]

lemma deriv_halfPhi : deriv halfPhi = fun s => 1 / 2 * phiD s :=
  funext fun s => ((hasDerivAt_phiTrunc s).const_mul (1 / 2)).deriv

lemma abs_deriv_halfPhi_le (s : ℝ) : |deriv halfPhi s| ≤ 1 := by
  rw [deriv_halfPhi]
  show |1 / 2 * phiD s| ≤ 1
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (phiD_nonneg s)]
  linarith [phiD_le_one s]

lemma abs_deriv2_halfPhi_le {c0 : ℝ} (hphi : ∀ r, |deriv phiD r| ≤ c0) (s : ℝ) :
    |deriv (deriv halfPhi) s| ≤ c0 := by
  rw [deriv_halfPhi]
  have h : deriv (fun s => 1 / 2 * phiD s) s = 1 / 2 * deriv phiD s :=
    ((contDiff_phiD.differentiable (by simp) s).hasDerivAt.const_mul (1 / 2)).deriv
  rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [hphi s, abs_nonneg (deriv phiD s)]

/-- **The bound (26) along the curve.** The load `A_k U_k(H_k)` of level `k`. -/
theorem load_gam_bounds (hn : 1 ≤ n) (c : Consts) (hCf : 0 < c.Cf) {c0 : ℝ}
    (hχ : ∀ r, |deriv chiCut r| ≤ c0 ∧ |deriv (deriv chiCut) r| ≤ c0)
    (hJ : ∀ r, |deriv Jcut r| ≤ c0 ∧ |deriv (deriv Jcut) r| ≤ c0)
    (hg : ∀ r, |deriv gCut r| ≤ c0 ∧ |deriv (deriv gCut) r| ≤ c0)
    (hphi : ∀ r, |deriv phiD r| ≤ c0)
    (hCg1 : 1 ≤ c.Cg) (hCg : c0 + 1 + Kg c.Cf c0 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hlam : 0 < c.lam) (hlam1 : c.lam ≤ 1 / 2) {Ξ : Coef n} (hΞ : Ξ ∈ Eadm c n)
    (x v : Point (dn n)) (k : Lvl n) :
    ContDiff ℝ 2 (fun t => gateProd c Ξ k (gam x v t) *
        Ucut c n k (field Ξ k (gam x v t))) ∧
      |deriv (fun t => gateProd c Ξ k (gam x v t) * Ucut c n k (field Ξ k (gam x v t))) 0| ≤
        2 * (KW c.Cf c0 + 1) * n * beta c n k * (‖v‖ / Real.sqrt n) ∧
      |deriv (deriv fun t => gateProd c Ξ k (gam x v t) *
          Ucut c n k (field Ξ k (gam x v t))) 0| ≤
        2 * (KW c.Cf c0 + 1) ^ 2 * n * lamN c n * (‖v‖ / Real.sqrt n) ^ 2 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : 0 ≤ c0 := (abs_nonneg _).trans (hχ 0).1
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = ‖v‖ / Real.sqrt n := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := by
    rw [hν]
    exact div_nonneg (norm_nonneg _) hs.le
  obtain ⟨β, hβd⟩ : ∃ β : ℝ, β = beta c n k := ⟨_, rfl⟩
  obtain ⟨lam, hlamd⟩ : ∃ lam : ℝ, lam = lamN c n := ⟨_, rfl⟩
  have hβ : 0 < β := by
    rw [hβd]
    exact Gate.beta_pos c hCg1 hη hlam n k
  have hl : 0 < lam := by
    rw [hlamd]
    exact lamN_pos c hlam n
  have hβl : β ≤ lam := by
    rw [hβd, hlamd]
    exact beta_le_lamN c hCg1 hη hη1 hlam hlam1 n k
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = lam / β := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [hr, le_div_iff₀ hβ]
    linarith
  obtain ⟨κ1, hκ1⟩ : ∃ κ1 : ℝ, κ1 = kap1 c.Cf c0 := ⟨_, rfl⟩
  obtain ⟨κ2, hκ2⟩ : ∃ κ2 : ℝ, κ2 = kap2 c.Cf c0 := ⟨_, rfl⟩
  have hκ10 : 0 ≤ κ1 := by
    rw [hκ1]
    exact kap1_nonneg hCf.le hc0
  have hκ20 : 0 ≤ κ2 := by
    rw [hκ2]
    exact kap2_nonneg hCf.le c0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = KW c.Cf c0 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact one_le_KW hCf.le hc0
  have hKa : (c0 + 1) * κ1 ≤ K := by
    rw [hK]
    unfold KW
    rw [← hκ1, ← hκ2]
    have h1 : 0 ≤ (c0 + 1) * (κ1 ^ 2 + κ2) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hKb : (c0 + 1) * (κ1 ^ 2 + κ2) ≤ K ^ 2 := by
    have h1 : (c0 + 1) * (κ1 ^ 2 + κ2) ≤ K := by
      rw [hK]
      unfold KW
      rw [← hκ1, ← hκ2]
      have h2 : 0 ≤ (c0 + 1) * κ1 := mul_nonneg (by linarith) hκ10
      linarith
    have h3 : K ≤ K ^ 2 := by
      calc K = K * 1 := (mul_one _).symm
        _ ≤ K * K := mul_le_mul_of_nonneg_left hK1 (by linarith)
        _ = K ^ 2 := (sq _).symm
    linarith
  rw [← hν, ← hβd, ← hlamd, ← hK]
  -- the field
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun t => field Ξ k (gam x v t) := ⟨_, rfl⟩
  obtain ⟨hH2, hH1b, hH2b⟩ := field_gam_bounds hn c hCf hχ hΞ x v k
  rw [← hH, ← hν, ← hκ1] at hH1b
  rw [← hH, ← hν, ← hκ2] at hH2b
  rw [← hH] at hH2
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = lam / ((n : ℝ) * β) := ⟨_, rfl⟩
  have hcc0 : 0 ≤ cc := by
    rw [hcc]
    positivity
  have hccn : cc * n = r := by
    rw [hcc, hr, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hn0.ne' hβ.ne') hβ.ne']
    ring
  have hf2 : ContDiff ℝ 2 (fun t => cc * H t) := contDiff_const.mul hH2
  have hf1b : |deriv (fun t => cc * H t) 0| ≤ κ1 * r * ν := by
    rw [deriv_const_mul_c2 cc hH2]
    show |cc * deriv H 0| ≤ _
    rw [abs_mul, abs_of_nonneg hcc0]
    calc cc * |deriv H 0| ≤ cc * (κ1 * n * ν) := mul_le_mul_of_nonneg_left hH1b hcc0
      _ = κ1 * (cc * n) * ν := by ring
      _ = κ1 * r * ν := by rw [hccn]
  have hf2b : |deriv (deriv fun t => cc * H t) 0| ≤ κ2 * r ^ 2 * ν ^ 2 := by
    rw [d2_const_mul cc hH2, abs_mul, abs_of_nonneg hcc0]
    calc cc * |deriv (deriv H) 0| ≤ cc * (κ2 * n * ν ^ 2) :=
          mul_le_mul_of_nonneg_left hH2b hcc0
      _ = κ2 * (cc * n) * ν ^ 2 := by ring
      _ = κ2 * r * ν ^ 2 := by rw [hccn]
      _ ≤ κ2 * r ^ 2 * ν ^ 2 := by
          have h1 : r ≤ r ^ 2 := by
            calc r = r * 1 := (mul_one _).symm
              _ ≤ r * r := mul_le_mul_of_nonneg_left hr1 (by linarith)
              _ = r ^ 2 := (sq _).symm
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hκ20) (sq_nonneg ν)
  -- the truncated field
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = r * ν := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact mul_nonneg (by linarith) hν0
  have hWF : F5 (fun t => halfPhi (cc * H t)) (K * r * ν) := by
    refine F5.comp contDiff_two_halfPhi hf2 (c := c0 + 1) abs_halfPhi_le
      (fun s => (abs_deriv_halfPhi_le s).trans (by linarith))
      (fun s => (abs_deriv2_halfPhi_le hphi s).trans (by linarith)) hf1b hf2b ?_ ?_
    · have e : (c0 + 1) * (κ1 * r * ν) = (c0 + 1) * κ1 * w := by
        rw [hw]
        ring
      have e' : K * r * ν = K * w := by
        rw [hw]
        ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_right hKa hw0
    · have e : (c0 + 1) * (κ1 * r * ν) ^ 2 + (c0 + 1) * (κ2 * r ^ 2 * ν ^ 2) =
          (c0 + 1) * (κ1 ^ 2 + κ2) * w ^ 2 := by
        rw [hw]
        ring
      have e' : (K * r * ν) ^ 2 = K ^ 2 * w ^ 2 := by
        rw [hw]
        ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_right hKb (sq_nonneg w)
  -- the gate product
  have hAF := gateProd_gam_F5 hn c hCf hχ hJ hg hCg1 hCg hη hη1 hlam hlam1 hΞ x v k
  rw [← hν, ← hβd, ← hlamd, ← hr] at hAF
  have hAW := hAF.mul hWF
  have hpar : r * ν + K * r * ν = (K + 1) * w := by
    rw [hw]
    ring
  rw [hpar] at hAW
  -- the load
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = 2 * n * β ^ 2 / lam := ⟨_, rfl⟩
  have hCst0 : 0 ≤ Cst := by
    rw [hCst]
    positivity
  have hCr : Cst * r = 2 * n * β := by
    rw [hCst, hr, div_mul_div_comm, div_eq_iff (mul_ne_zero hl.ne' hβ.ne')]
    ring
  have hCr2 : Cst * r ^ 2 = 2 * n * lam := by
    rw [hCst, hr, div_pow, div_mul_div_comm, div_eq_iff (by positivity)]
    ring
  have hLfun : (fun t => gateProd c Ξ k (gam x v t) * Ucut c n k (field Ξ k (gam x v t))) =
      fun t => Cst * (gateProd c Ξ k (gam x v t) * halfPhi (cc * H t)) := by
    funext t
    have harg : lamN c n * field Ξ k (gam x v t) / ((n : ℝ) * beta c n k) = cc * H t := by
      rw [hcc, hH, hlamd, hβd]
      ring
    show gateProd c Ξ k (gam x v t) * ((n : ℝ) * beta c n k ^ 2 / lamN c n *
      phiTrunc (lamN c n * field Ξ k (gam x v t) / ((n : ℝ) * beta c n k))) = _
    rw [harg, hCst, hβd, hlamd]
    unfold halfPhi
    ring
  rw [hLfun]
  refine ⟨contDiff_const.mul hAW.smooth, ?_, ?_⟩
  · rw [deriv_const_mul_c2 Cst hAW.smooth]
    show |Cst * deriv (fun t => gateProd c Ξ k (gam x v t) * halfPhi (cc * H t)) 0| ≤ _
    rw [abs_mul, abs_of_nonneg hCst0]
    calc Cst * |deriv (fun t => gateProd c Ξ k (gam x v t) * halfPhi (cc * H t)) 0|
        ≤ Cst * ((K + 1) * w) := mul_le_mul_of_nonneg_left hAW.der1 hCst0
      _ = (K + 1) * (Cst * r) * ν := by
          rw [hw]
          ring
      _ = 2 * (K + 1) * n * β * ν := by
          rw [hCr]
          ring
  · rw [d2_const_mul Cst hAW.smooth, abs_mul, abs_of_nonneg hCst0]
    calc Cst * |deriv (deriv fun t => gateProd c Ξ k (gam x v t) * halfPhi (cc * H t)) 0|
        ≤ Cst * ((K + 1) * w) ^ 2 := mul_le_mul_of_nonneg_left hAW.der2 hCst0
      _ = (K + 1) ^ 2 * (Cst * r ^ 2) * ν ^ 2 := by
          rw [hw]
          ring
      _ = 2 * (K + 1) ^ 2 * n * lam * ν ^ 2 := by
          rw [hCr2]
          ring

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Prop42.Hessian ====================

section

/-!
# Proposition 4.2 (2): the Hessian of the prefix potentials

Zhou, Suzuki, arXiv:2611.05813, Proposition 4.2 (2) (p. 29): on the admissible event,
`I <= Hess V_i <= 2 I`.

Write `V = B + W` with `W = Σ_k A_k U_k(H_k)`. By `hess_via_curve`,
`⟨v, D(grad W)(x) v⟩ = (W ∘ γ_{x,v})''(0) - (W ∘ γ_{x,a})'(0)` with `a = γ_{x,v}''(0)`,
`‖a‖ ≤ 4 ‖v‖²/√n`. The bounds of `Load.lean`, summed over at most `h + 1` levels and with
`β_k ≤ λ`, give `|⟨v, D(grad W)(x) v⟩| ≤ (h+1) λ K ‖v‖² ≤ λ_* K ‖v‖²`,
`K = 2 (K_W + 1)² + 8 (K_W + 1)`; and `⟨v, D(grad B)(x) v⟩ = (3/2) ‖v‖²`.
-/

open scoped RealInnerProductSpace Topology ContDiff

namespace SampQueryLB.Dev.Prop42

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## The quadratic base -/

lemma fderiv_Bq {d : ℕ} (y w : Point d) : fderiv ℝ (Bq (d := d)) y w = 3 / 2 * ⟪y, w⟫ := by
  have hB := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have h2 : HasFDerivAt (fun z : Point d => 3 / 4 * ‖z‖ ^ 2)
      ((3 / 4 : ℝ) • (2 • innerSL ℝ y)) y := hB.const_mul (3 / 4)
  have h3 : fderiv ℝ (Bq (d := d)) y = (3 / 4 : ℝ) • (2 • innerSL ℝ y) := h2.fderiv
  rw [h3]
  simp [innerSL_apply_apply]
  ring

lemma contDiff_Bq {d : ℕ} : ContDiff ℝ ∞ (Bq (d := d)) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

lemma gradient_Bq {d : ℕ} (y : Point d) : gradient (Bq (d := d)) y = (3 / 2 : ℝ) • y := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient_eq, fderiv_Bq, real_inner_smul_left]

/-! ## The sum of the loads -/

/-- `W = V - B = Σ_{k<m} A_k U_k(H_k)`. -/
noncomputable def Wsum (c : Consts) (Ξ : Coef n) (m : ℕ) (y : Point (dn n)) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Lvl n => (k : ℕ) < m),
    gateProd c Ξ k y * Ucut c n k (field Ξ k y)

lemma Vpre_eq_add (c : Consts) (Ξ : Coef n) (m : ℕ) :
    Vpre c Ξ m = fun y => Bq y + Wsum c Ξ m y := rfl

lemma contDiff_Wsum (c : Consts) (Ξ : Coef n) (m : ℕ) : ContDiff ℝ ∞ (Wsum c Ξ m) := by
  have h : Wsum c Ξ m = fun y => Vpre c Ξ m y - Bq y := by
    funext y
    rw [Vpre_eq_add]
    ring
  rw [h]
  exact (contDiff_Vpre c Ξ m).sub contDiff_Bq

/-- `K = 2 (K_W + 1)² + 8 (K_W + 1)`. -/
noncomputable def Ktot (Cf c0 : ℝ) : ℝ := 2 * (KW Cf c0 + 1) ^ 2 + 8 * (KW Cf c0 + 1)

section Bounds

variable (hn : 1 ≤ n) (c : Consts) (hCf : 0 < c.Cf) {c0 : ℝ}
  (hχ : ∀ r, |deriv chiCut r| ≤ c0 ∧ |deriv (deriv chiCut) r| ≤ c0)
  (hJ : ∀ r, |deriv Jcut r| ≤ c0 ∧ |deriv (deriv Jcut) r| ≤ c0)
  (hg : ∀ r, |deriv gCut r| ≤ c0 ∧ |deriv (deriv gCut) r| ≤ c0)
  (hphi : ∀ r, |deriv phiD r| ≤ c0)
  (hCg1 : 1 ≤ c.Cg) (hCg : c0 + 1 + Kg c.Cf c0 ≤ c.Cg) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
  (hlam : 0 < c.lam) (hlam1 : c.lam ≤ 1 / 2) {Ξ : Coef n} (hΞ : Ξ ∈ Eadm c n)

include hn hCf hχ hJ hg hphi hCg1 hCg hη hη1 hlam hlam1 hΞ in
/-- The sum of the loads along the curve. -/
lemma Wsum_gam_bounds (m : ℕ) (x v : Point (dn n)) :
    |deriv (fun t => Wsum c Ξ m (gam x v t)) 0| ≤
        ((hh n : ℝ) + 1) * (2 * (KW c.Cf c0 + 1) * n * lamN c n * (‖v‖ / Real.sqrt n)) ∧
      |deriv (deriv fun t => Wsum c Ξ m (gam x v t)) 0| ≤
        ((hh n : ℝ) + 1) * (2 * (KW c.Cf c0 + 1) ^ 2 * n * lamN c n *
          (‖v‖ / Real.sqrt n) ^ 2) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : 0 ≤ c0 := (abs_nonneg _).trans (hχ 0).1
  have hK1 := one_le_KW hCf.le hc0
  have hl := lamN_pos c hlam n
  have hν0 : 0 ≤ ‖v‖ / Real.sqrt n := div_nonneg (norm_nonneg _) hs.le
  have hL := fun k : Lvl n =>
    load_gam_bounds hn c hCf hχ hJ hg hphi hCg1 hCg hη hη1 hlam hlam1 hΞ x v k
  have hfun : (fun t => Wsum c Ξ m (gam x v t)) = fun t =>
      ∑ k ∈ Finset.univ.filter (fun k : Lvl n => (k : ℕ) < m),
        gateProd c Ξ k (gam x v t) * Ucut c n k (field Ξ k (gam x v t)) := rfl
  have hc2 : ∀ k ∈ Finset.univ.filter (fun k : Lvl n => (k : ℕ) < m),
      ContDiff ℝ 2 (fun t => gateProd c Ξ k (gam x v t) *
        Ucut c n k (field Ξ k (gam x v t))) := fun k _ => (hL k).1
  have hcard : ((Finset.univ.filter (fun k : Lvl n => (k : ℕ) < m)).card : ℝ) ≤
      (hh n : ℝ) + 1 := by
    have h1 : (Finset.univ.filter (fun k : Lvl n => (k : ℕ) < m)).card ≤ hh n + 1 := by
      have h2 := Finset.card_filter_le (Finset.univ : Finset (Lvl n))
        (fun k : Lvl n => (k : ℕ) < m)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      exact h2
    exact_mod_cast h1
  rw [hfun]
  constructor
  · rw [deriv_sum_c2 _ _ hc2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ k ∈ Finset.univ.filter (fun k : Lvl n => (k : ℕ) < m),
        |deriv (fun t => gateProd c Ξ k (gam x v t) *
          Ucut c n k (field Ξ k (gam x v t))) 0| ≤
        2 * (KW c.Cf c0 + 1) * n * lamN c n * (‖v‖ / Real.sqrt n) := by
      intro k _
      refine (hL k).2.1.trans ?_
      have hβl := beta_le_lamN c hCg1 hη hη1 hlam hlam1 n k
      have h3 : 2 * (KW c.Cf c0 + 1) * n * beta c n k ≤ 2 * (KW c.Cf c0 + 1) * n * lamN c n :=
        mul_le_mul_of_nonneg_left hβl (by positivity)
      exact mul_le_mul_of_nonneg_right h3 hν0
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  · rw [d2_sum_c2 _ _ hc2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => (hL k).2.2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)

include hn hCf hχ hJ hg hphi hCg1 hCg hη hη1 hlam hlam1 hΞ in
/-- The Hessian form of the sum of the loads. -/
theorem hess_Wsum_bound (m : ℕ) (x v : Point (dn n)) :
    |⟪v, fderiv ℝ (gradient (Wsum c Ξ m)) x v⟫| ≤
      ((hh n : ℝ) + 1) * lamN c n * Ktot c.Cf c0 * ‖v‖ ^ 2 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : 0 ≤ c0 := (abs_nonneg _).trans (hχ 0).1
  have hK1 := one_le_KW hCf.le hc0
  have hl := lamN_pos c hlam n
  have hW2 : ContDiff ℝ 2 (Wsum c Ξ m) := contDiff_two_of_infty (contDiff_Wsum c Ξ m)
  obtain ⟨_, h2⟩ := hess_via_curve hn hW2 x v
  obtain ⟨h3, _⟩ := hess_via_curve hn hW2 x (acc x v)
  rw [h2, h3]
  obtain ⟨_, b2⟩ := Wsum_gam_bounds hn c hCf hχ hJ hg hphi hCg1 hCg hη hη1 hlam hlam1 hΞ m x v
  obtain ⟨b1, _⟩ := Wsum_gam_bounds hn c hCf hχ hJ hg hphi hCg1 hCg hη hη1 hlam hlam1 hΞ m x
    (acc x v)
  have hsq : (n : ℝ) * (‖v‖ / Real.sqrt n) ^ 2 = ‖v‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn0.le, mul_div_assoc', mul_comm, mul_div_assoc,
      div_self hn0.ne', mul_one]
  have hacc := norm_acc_le hn x v
  have hna : (n : ℝ) * (‖acc x v‖ / Real.sqrt n) ≤ 4 * ‖v‖ ^ 2 := by
    have h4 : (n : ℝ) * (‖acc x v‖ / Real.sqrt n) = Real.sqrt n * ‖acc x v‖ := by
      have h5 : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn0.le).symm
      rw [mul_div_assoc', div_eq_iff hs.ne']
      calc (n : ℝ) * ‖acc x v‖ = Real.sqrt n * Real.sqrt n * ‖acc x v‖ := by rw [← h5]
        _ = Real.sqrt n * ‖acc x v‖ * Real.sqrt n := by ring
    rw [h4]
    calc Real.sqrt n * ‖acc x v‖ ≤ Real.sqrt n * (4 * ‖v‖ ^ 2 / Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hacc hs.le
      _ = 4 * ‖v‖ ^ 2 := by
          rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hs.ne', mul_one]
  have hh0 : (0 : ℝ) ≤ (hh n : ℝ) + 1 := by positivity
  have hb2' : |deriv (deriv fun t => Wsum c Ξ m (gam x v t)) 0| ≤
      ((hh n : ℝ) + 1) * (2 * (KW c.Cf c0 + 1) ^ 2 * lamN c n * ‖v‖ ^ 2) := by
    refine b2.trans (le_of_eq ?_)
    rw [← hsq]
    ring
  have hb1' : |deriv (fun t => Wsum c Ξ m (gam x (acc x v) t)) 0| ≤
      ((hh n : ℝ) + 1) * (8 * (KW c.Cf c0 + 1) * lamN c n * ‖v‖ ^ 2) := by
    refine b1.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hh0
    have h6 : 2 * (KW c.Cf c0 + 1) * n * lamN c n * (‖acc x v‖ / Real.sqrt n) =
        2 * (KW c.Cf c0 + 1) * lamN c n * ((n : ℝ) * (‖acc x v‖ / Real.sqrt n)) := by ring
    rw [h6]
    have h7 : 2 * (KW c.Cf c0 + 1) * lamN c n * ((n : ℝ) * (‖acc x v‖ / Real.sqrt n)) ≤
        2 * (KW c.Cf c0 + 1) * lamN c n * (4 * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hna (by positivity)
    linarith
  have h8 := abs_sub (deriv (deriv fun t => Wsum c Ξ m (gam x v t)) 0)
    (deriv (fun t => Wsum c Ξ m (gam x (acc x v) t)) 0)
  unfold Ktot
  have h9 : ((hh n : ℝ) + 1) * lamN c n *
      (2 * (KW c.Cf c0 + 1) ^ 2 + 8 * (KW c.Cf c0 + 1)) * ‖v‖ ^ 2 =
      ((hh n : ℝ) + 1) * (2 * (KW c.Cf c0 + 1) ^ 2 * lamN c n * ‖v‖ ^ 2) +
      ((hh n : ℝ) + 1) * (8 * (KW c.Cf c0 + 1) * lamN c n * ‖v‖ ^ 2) := by ring
  rw [h9]
  linarith

include hn hCf hχ hJ hg hphi hCg1 hCg hη hη1 hlam hlam1 hΞ in
/-- **Proposition 4.2 (2), the Hessian bounds.** If `λ_* K ≤ 1/2`, then
`I <= Hess V_i <= 2 I` for every prefix potential. -/
theorem hessianBetween_Vpre (hlamK : c.lam * Ktot c.Cf c0 ≤ 1 / 2) (m : ℕ) :
    HessianBetween (Vpre c Ξ m) 1 2 := by
  intro x v
  have hW2 : ContDiff ℝ 2 (Wsum c Ξ m) := contDiff_two_of_infty (contDiff_Wsum c Ξ m)
  have hG := differentiable_gradient hW2
  have hgrad : gradient (Vpre c Ξ m) = fun y => (3 / 2 : ℝ) • y + gradient (Wsum c Ξ m) y := by
    funext y
    refine ext_inner_right ℝ fun w => ?_
    have hBd : HasFDerivAt (Bq (d := dn n)) (fderiv ℝ Bq y) y :=
      (contDiff_Bq.differentiable (by simp) y).hasFDerivAt
    have hWd : HasFDerivAt (Wsum c Ξ m) (fderiv ℝ (Wsum c Ξ m) y) y :=
      ((contDiff_Wsum c Ξ m).differentiable (by simp) y).hasFDerivAt
    have hsum : HasFDerivAt (fun y => Bq y + Wsum c Ξ m y)
        (fderiv ℝ Bq y + fderiv ℝ (Wsum c Ξ m) y) y := hBd.add hWd
    rw [inner_gradient_eq, Vpre_eq_add, hsum.fderiv, inner_add_left, inner_gradient_eq,
      real_inner_smul_left]
    show fderiv ℝ Bq y w + fderiv ℝ (Wsum c Ξ m) y w = _
    rw [fderiv_Bq]
  have hlin : HasFDerivAt (fun y : Point (dn n) => (3 / 2 : ℝ) • y)
      ((3 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Point (dn n))) x :=
    (ContinuousLinearMap.id ℝ (Point (dn n))).hasFDerivAt.const_smul (3 / 2 : ℝ)
  have hsum2 : HasFDerivAt (fun y => (3 / 2 : ℝ) • y + gradient (Wsum c Ξ m) y)
      ((3 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Point (dn n)) +
        fderiv ℝ (gradient (Wsum c Ξ m)) x) x := hlin.add (hG x).hasFDerivAt
  have hval : ⟪v, fderiv ℝ (gradient (Vpre c Ξ m)) x v⟫ =
      3 / 2 * ‖v‖ ^ 2 + ⟪v, fderiv ℝ (gradient (Wsum c Ξ m)) x v⟫ := by
    rw [hgrad, hsum2.fderiv]
    show ⟪v, (3 / 2 : ℝ) • v + fderiv ℝ (gradient (Wsum c Ξ m)) x v⟫ = _
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hb := hess_Wsum_bound hn c hCf hχ hJ hg hphi hCg1 hCg hη hη1 hlam hlam1 hΞ m x v
  have hc0 : 0 ≤ c0 := (abs_nonneg _).trans (hχ 0).1
  have hK1 := one_le_KW hCf.le hc0
  have hKt0 : 0 ≤ Ktot c.Cf c0 := by
    unfold Ktot
    positivity
  have hhl : ((hh n : ℝ) + 1) * lamN c n ≤ c.lam := by
    unfold lamN
    have hh1 : (1 : ℝ) ≤ (hh n : ℝ) + 1 := by
      have h0 : (0 : ℝ) ≤ (hh n : ℝ) := Nat.cast_nonneg _
      linarith
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h2 : (hh n : ℝ) + 1 ≤ ((hh n : ℝ) + 1) ^ 2 := by
      calc (hh n : ℝ) + 1 = ((hh n : ℝ) + 1) * 1 := (mul_one _).symm
        _ ≤ ((hh n : ℝ) + 1) * ((hh n : ℝ) + 1) := mul_le_mul_of_nonneg_left hh1 (by linarith)
        _ = ((hh n : ℝ) + 1) ^ 2 := (sq _).symm
    linarith [mul_le_mul_of_nonneg_left h2 hlam.le]
  have hfin : ((hh n : ℝ) + 1) * lamN c n * Ktot c.Cf c0 * ‖v‖ ^ 2 ≤ 1 / 2 * ‖v‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hhl hKt0).trans hlamK
  have habs := abs_le.1 (hb.trans hfin)
  rw [hval]
  constructor <;> linarith [habs.1, habs.2]

end Bounds

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Prop42.Even ====================

section

/-!
# The potentials are even (Lemma 4.1 (2))

Zhou, Suzuki, arXiv:2611.05813, Lemma 4.1 (2) (p. 25): `V_i` is even in each block. Here only
the consequence `V_i(-x) = V_i(x)` is recorded: the norms of the blocks do not change under
`x ↦ -x`, the directions change sign, and `ψ_i^{⊗p}` has `p S_i` slots with `p` even.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Prop42

open SampQueryLB.WarmSLC SampQueryLB.Dev.Tensor SampQueryLB.Dev.Gate OAI.LogConcaveSampling

variable {n : ℕ}

lemma blk_neg (x : Point (dn n)) (j : Lvl n) : blk (-x) j = -blk x j := by
  ext a
  rfl

lemma dir_neg (x : Point (dn n)) (j : Lvl n) : dir (-x) j = -dir x j := by
  unfold dir
  rw [blk_neg, norm_neg, smul_neg]

lemma Ccut_neg (i : Lvl n) (x : Point (dn n)) : Ccut i (-x) = Ccut i x := by
  unfold Ccut
  exact Finset.prod_congr rfl fun l _ => by rw [blk_neg, norm_neg]

lemma even_deg (p : Deg n) : Even p.1 := by
  have h := p.2
  unfold degs at h
  rw [Finset.mem_filter] at h
  exact h.2.2

lemma tensorPow_neg (i : Lvl n) (p : Deg n) (u : Lvl n → Point n)
    (ι : Fin (p.1 * S n i) → Fin n) :
    tensorPow i p.1 (fun j => -u j) ι = tensorPow i p.1 u ι := by
  rw [tensorPow_eq_prod, tensorPow_eq_prod]
  have h : ∀ m : Fin (p.1 * S n i), (fun j => -u j) (sl i p m) (ι m) = -(u (sl i p m) (ι m)) :=
    fun m => rfl
  simp_rw [h]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
    Even.neg_one_pow ((even_deg p).mul_right _), one_mul]

lemma angF_neg (Ξ : Coef n) (i : Lvl n) (p : Deg n) (u : Lvl n → Point n) :
    angF Ξ i p (fun j => -u j) = angF Ξ i p u := by
  unfold angF
  simp_rw [tensorPow_neg]

lemma fieldp_neg (Ξ : Coef n) (i : Lvl n) (p : Deg n) (x : Point (dn n)) :
    fieldp Ξ i p (-x) = fieldp Ξ i p x := by
  have hd : dir (-x) = fun j => -dir x j := funext fun j => dir_neg x j
  rw [fieldp_eq_mul, fieldp_eq_mul, Ccut_neg, hd, angF_neg]

lemma field_neg (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) : field Ξ i (-x) = field Ξ i x := by
  rw [field_eq_sum, field_eq_sum]
  exact Finset.sum_congr rfl fun p _ => fieldp_neg Ξ i p x

lemma energy_neg (Ξ : Coef n) (i : Lvl n) (p : Deg n) (x : Point (dn n)) :
    energy Ξ i p (-x) = energy Ξ i p x := by
  unfold energy
  rw [fieldp_neg]

lemma gate_neg (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    gate c Ξ i (-x) = gate c Ξ i x := by
  rw [gate_eq, gate_eq]
  have h1 : coshSum c Ξ i (-x) = coshSum c Ξ i x := by
    unfold coshSum
    exact Finset.sum_congr rfl fun p _ => by rw [energy_neg]
  have h2 : (∏ j ∈ Finset.univ.filter (fun j : Lvl n => i ≤ j),
        Jcut (‖blk (-x) j‖ / Real.sqrt n)) =
      ∏ j ∈ Finset.univ.filter (fun j : Lvl n => i ≤ j), Jcut (‖blk x j‖ / Real.sqrt n) :=
    Finset.prod_congr rfl fun j _ => by rw [blk_neg, norm_neg]
  rw [h1, h2]

lemma gateProd_neg (c : Consts) (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    gateProd c Ξ i (-x) = gateProd c Ξ i x := by
  unfold gateProd
  exact Finset.prod_congr rfl fun j _ => gate_neg c Ξ j x

/-- **Lemma 4.1 (2).** The prefix potentials are even. -/
theorem Vpre_neg (c : Consts) (Ξ : Coef n) (m : ℕ) (x : Point (dn n)) :
    Vpre c Ξ m (-x) = Vpre c Ξ m x := by
  have hs : ∀ j : Lvl n, gateProd c Ξ j (-x) * Ucut c n j (field Ξ j (-x)) =
      gateProd c Ξ j x * Ucut c n j (field Ξ j x) := fun j => by
    rw [gateProd_neg, field_neg]
  unfold Vpre Bq
  rw [norm_neg]
  simp only [hs]

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Prop42.Minimizer ====================

section

/-!
# The minimizer and the mean of an even strongly convex potential

Zhou, Suzuki, arXiv:2611.05813, Proposition 4.2 (2), last sentence (p. 29): from
`I <= Hess V` and Lemma 4.1 (2), `grad V(0) = 0` and `V` is even, hence
`V(x) ≥ V(0) + ‖x‖²/2`, `0` is the unique minimizer, `∫ ‖x‖ dπ < ∞` and `∫ x dπ = 0`.

For a `C²` even function `V` with `⟨v, D(grad V)(x) v⟩ ≥ ‖v‖²`:

* the gradient at `0` vanishes (an even function);
* along a ray, `t ↦ ⟨grad V(t x), x⟩ - t ‖x‖²` is nondecreasing and vanishes at `0`, so
  `t ↦ V(t x) - t² ‖x‖²/2` is nondecreasing on `[0, ∞)`;
* `e^{-V(x)} ‖x‖ ≤ e^{-V(0)} e^{-‖x‖²/4}`, which is integrable, and `x ↦ e^{-V(x)} x` is odd.
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace SampQueryLB.Dev.Prop42

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

variable {d : ℕ} {V : Point d → ℝ}

/-- The gradient of an even differentiable function vanishes at the origin. -/
lemma gradient_zero_of_even (hV : Differentiable ℝ V) (heven : ∀ x, V (-x) = V x) :
    gradient V 0 = 0 := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient_eq, inner_zero_left]
  have hneg : HasFDerivAt (fun x : Point d => -x) (-ContinuousLinearMap.id ℝ (Point d)) 0 :=
    (hasFDerivAt_id (0 : Point d)).neg
  have hV0 : HasFDerivAt V (fderiv ℝ V 0) (-(0 : Point d)) := by
    rw [neg_zero]
    exact (hV 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Point d => V (-x))
      ((fderiv ℝ V 0).comp (-ContinuousLinearMap.id ℝ (Point d))) 0 := hV0.comp 0 hneg
  have h2 : (fun x : Point d => V (-x)) = V := funext heven
  rw [h2] at h1
  have h3 := h1.unique (hV 0).hasFDerivAt
  have h4 : (fderiv ℝ V 0).comp (-ContinuousLinearMap.id ℝ (Point d)) w = fderiv ℝ V 0 w := by
    rw [h3]
  have h5 : (fderiv ℝ V 0).comp (-ContinuousLinearMap.id ℝ (Point d)) w = -(fderiv ℝ V 0 w) := by
    show fderiv ℝ V 0 (-w) = _
    rw [map_neg]
  linarith

/-- `V(x) ≥ V(0) + ‖x‖²/2` for an even `C²` function with `Hess V >= I`. -/
theorem quad_growth (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) (x : Point d) : V 0 + ‖x‖ ^ 2 / 2 ≤ V x := by
  have hVd : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hG := differentiable_gradient hV
  have hg0 := gradient_zero_of_even hVd heven
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s • x) x t := fun t => by
    have h := (hasDerivAt_id' t).smul_const x
    rw [one_smul] at h
    exact h
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => V (s • x)) ⟪gradient V (t • x), x⟫ t := fun t => by
    have h := (hVd (t • x)).hasFDerivAt.comp_hasDerivAt t (hline t)
    rw [inner_gradient_eq]
    exact h
  have h2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ⟪gradient V (s • x), x⟫)
      ⟪fderiv ℝ (gradient V) (t • x) x, x⟫ t := fun t => by
    have h := (hG (t • x)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h' := h.inner ℝ (hasDerivAt_const t x)
    rw [inner_zero_right, zero_add] at h'
    exact h'
  have hψd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ⟪gradient V (s • x), x⟫ - s * ‖x‖ ^ 2)
      (⟪fderiv ℝ (gradient V) (t • x) x, x⟫ - ‖x‖ ^ 2) t := fun t => by
    have h := (h2 t).sub ((hasDerivAt_id' t).mul_const (‖x‖ ^ 2))
    rw [one_mul] at h
    exact h
  have hψmono : Monotone (fun s : ℝ => ⟪gradient V (s • x), x⟫ - s * ‖x‖ ^ 2) :=
    monotone_of_deriv_nonneg (fun t => (hψd t).differentiableAt) (fun t => by
      rw [(hψd t).deriv]
      have h := (hH (t • x) x).1
      rw [real_inner_comm] at h
      linarith)
  have hψ0 : ⟪gradient V ((0 : ℝ) • x), x⟫ - (0 : ℝ) * ‖x‖ ^ 2 = 0 := by
    rw [zero_smul, hg0, inner_zero_left, zero_mul, sub_zero]
  have hsq : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 / 2 * ‖x‖ ^ 2) (t * ‖x‖ ^ 2) t := fun t => by
    have h := (((hasDerivAt_id' t).pow 2).div_const 2).mul_const (‖x‖ ^ 2)
    refine h.congr_deriv ?_
    simp
  have hhd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => V (s • x) - s ^ 2 / 2 * ‖x‖ ^ 2)
      (⟪gradient V (t • x), x⟫ - t * ‖x‖ ^ 2) t := fun t => (h1 t).sub (hsq t)
  have hmono : MonotoneOn (fun s : ℝ => V (s • x) - s ^ 2 / 2 * ‖x‖ ^ 2) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun t => (hhd t).continuousAt).continuousOn
      (fun t _ => (hhd t).differentiableAt.differentiableWithinAt) (fun t ht => by
        rw [(hhd t).deriv]
        rw [interior_Ici] at ht
        have h := hψmono (le_of_lt ht)
        have h' : ⟪gradient V ((0 : ℝ) • x), x⟫ - (0 : ℝ) * ‖x‖ ^ 2 ≤
            ⟪gradient V (t • x), x⟫ - t * ‖x‖ ^ 2 := h
        rw [hψ0] at h'
        exact h')
  have hfin := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
  have hfin' : V ((0 : ℝ) • x) - (0 : ℝ) ^ 2 / 2 * ‖x‖ ^ 2 ≤
      V ((1 : ℝ) • x) - (1 : ℝ) ^ 2 / 2 * ‖x‖ ^ 2 := hfin
  rw [zero_smul, one_smul] at hfin'
  linarith

/-- `0` is the unique minimizer. -/
theorem lt_of_ne_zero (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) {x : Point d} (hx : x ≠ 0) : V 0 < V x := by
  have h := quad_growth hV heven hH x
  have h2 : 0 < ‖x‖ ^ 2 / 2 := by
    have h3 := norm_pos_iff.2 hx
    positivity
  linarith

lemma integrable_gauss_quarter : Integrable (fun x : Point d => Real.exp (-(1 / 4) * ‖x‖ ^ 2)) := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Point d)
    (b := (1 / 4 : Complex)) (by norm_num) 0 0
  refine hc.norm.congr (Filter.Eventually.of_forall fun v => ?_)
  show ‖Complex.exp (-(1 / 4 : Complex) * (‖v‖ : Complex) ^ 2 + 0 * ((⟪(0 : Point d), v⟫ : ℝ) : Complex))‖ = _
  rw [Complex.norm_exp]
  congr 1
  rw [zero_mul, add_zero, ← Complex.ofReal_pow]
  have e : (-(1 / 4 : Complex) * ((‖v‖ ^ 2 : ℝ) : Complex)) = ((-(1 / 4) * ‖v‖ ^ 2 : ℝ) : Complex) := by
    push_cast
    ring
  rw [e, Complex.ofReal_re]

/-- The Gibbs measure of an even `C²` potential with `Hess V >= I` has mean zero. -/
theorem meanZero_gibbs (hV : ContDiff ℝ 2 V) (heven : ∀ x, V (-x) = V x)
    (hH : HessianBetween V 1 2) : MeanZero (gibbs V) := by
  have hq := quad_growth hV heven hH
  have hVc : Continuous V := hV.continuous
  have hdm : Measurable (gibbsDensity V) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hVc.measurable.neg)
  have hdlt : ∀ᵐ x ∂(volume : Measure (Point d)), gibbsDensity V x < ∞ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have htoReal : ∀ x, (gibbsDensity V x).toReal = Real.exp (-V x) := fun x =>
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hcont : Continuous fun x : Point d => Real.exp (-V x) • x :=
    (Real.continuous_exp.comp hVc.neg).smul continuous_id
  have hF : Integrable (fun x : Point d => Real.exp (-V x) • x) volume := by
    have hmaj : Integrable (fun x : Point d =>
        Real.exp (-V 0) * Real.exp (-(1 / 4) * ‖x‖ ^ 2)) volume :=
      integrable_gauss_quarter.const_mul _
    refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := hq x
    have h2 : Real.exp (-V x) ≤ Real.exp (-V 0) * Real.exp (-(‖x‖ ^ 2 / 2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h3 : ‖x‖ ≤ Real.exp (‖x‖ ^ 2 / 4) := by
      have h := Real.add_one_le_exp (‖x‖ ^ 2 / 4)
      have h5 := sq_nonneg (‖x‖ - 2)
      have e : (‖x‖ - 2) ^ 2 = ‖x‖ ^ 2 - 4 * ‖x‖ + 4 := by ring
      rw [e] at h5
      linarith
    have h4 : Real.exp (-(‖x‖ ^ 2 / 2)) * ‖x‖ ≤ Real.exp (-(1 / 4) * ‖x‖ ^ 2) := by
      calc Real.exp (-(‖x‖ ^ 2 / 2)) * ‖x‖
          ≤ Real.exp (-(‖x‖ ^ 2 / 2)) * Real.exp (‖x‖ ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = Real.exp (-(1 / 4) * ‖x‖ ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
    calc Real.exp (-V x) * ‖x‖
        ≤ Real.exp (-V 0) * Real.exp (-(‖x‖ ^ 2 / 2)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ Real.exp (-V 0) * Real.exp (-(1 / 4) * ‖x‖ ^ 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
  have hInt' : Integrable (fun x : Point d => x) (volume.withDensity (gibbsDensity V)) := by
    rw [integrable_withDensity_iff_integrable_smul' hdm hdlt]
    simp_rw [htoReal]
    exact hF
  have hpart : partition V ≠ 0 := by
    have hpos : 0 < ∫⁻ x, gibbsDensity V x ∂(volume : Measure (Point d)) := by
      rw [lintegral_pos_iff_support hdm]
      have hsupp : Function.support (gibbsDensity V) = Set.univ := by
        ext x
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      rw [hsupp]
      exact isOpen_univ.measure_pos volume Set.univ_nonempty
    exact hpos.ne'
  have hc : (partition V)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hpart
  refine ⟨hInt'.smul_measure hc, ?_⟩
  have hodd : ∫ x : Point d, Real.exp (-V x) • x = 0 := by
    have h1 := integral_neg_eq_self (fun x : Point d => Real.exp (-V x) • x) volume
    have h2 : (fun x : Point d => Real.exp (-V (-x)) • (-x)) =
        fun x => -(Real.exp (-V x) • x) := by
      funext x
      rw [heven, smul_neg]
    rw [h2, integral_neg] at h1
    have h3 : (2 : ℝ) • ∫ x : Point d, Real.exp (-V x) • x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  show ∫ x, x ∂((partition V)⁻¹ • volume.withDensity (gibbsDensity V)) = 0
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hdm hdlt]
  simp_rw [htoReal]
  rw [hodd, smul_zero]

end SampQueryLB.Dev.Prop42

end

-- ==================== P2M.SampQueryLB.Proposition42 ====================

section

/-!
# Proposition 4.2: admissibility and parameter bounds

Zhou, Suzuki, arXiv:2611.05813, Proposition 4.2 (p. 27).

The constants are chosen in the order of the source: `C_f ≥ 5` (for (1)); then
`C_g ≥ c₀ + 1 + K_g(C_f)` (for the gate bounds (25)); then `λ_* ≤ 1/(2 K(C_f))` (for the Hessian).
No condition on `η_*` beyond `0 < η_* ≤ 1` is needed. The threshold on `n` comes from
`β_h ≥ n^{-1/16}`.
-/

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC SampQueryLB.Dev.Prop42

/-- **Proposition 4.2.** -/
theorem proposition_4_2_main :
    ForChosenConstants fun c =>
      (∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
        (mu n (Eadm c n)ᶜ ≤
          ENNReal.ofReal (2 * ((hh n : ℝ) + 1) * PP n * Real.exp (-(n : ℝ)))) ∧
        (∀ Ξ ∈ Eadm c n, ∀ i : Lvl n,
          HessianBetween (Vpre c Ξ (i + 1)) 1 2 ∧
          (∀ x, x ≠ 0 → Vpre c Ξ (i + 1) 0 < Vpre c Ξ (i + 1) x) ∧
          MeanZero (gibbs (Vpre c Ξ (i + 1)))) ∧
        (∀ i : ℕ, i < hh n → beta c n (i + 1) < beta c n i) ∧
        (n : ℝ) ^ (-(1 / 16 : ℝ)) ≤ beta c n (hh n)) ∧
      (∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
        Real.log (S n 0) ≤ C * Real.log n ^ ((2 : ℝ) / 3)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
        ∀ (i : Lvl n) (p : Deg n), (n : ℝ) ^ (-ε) ≤ aa n i p) := by
  obtain ⟨c0, hc0, hχ, hJ, hg, hphi⟩ := exists_cut_const
  refine ⟨5, fun Cf hCf0 hCf5 => ⟨c0 + 1 + Kg Cf c0, fun Cg hCg1 hCg => ?_⟩⟩
  have hK1 := one_le_KW hCf0.le hc0
  have hKt : 0 < Ktot Cf c0 := by
    unfold Ktot
    positivity
  refine ⟨1, one_pos, 1 / (2 * Ktot Cf c0), by positivity,
    fun eta lam hη hη1 _ hlam hlam1 hlam0 _ => ?_⟩
  have hlamK : lam * Ktot Cf c0 ≤ 1 / 2 := by
    have h1 : lam * Ktot Cf c0 ≤ 1 / (2 * Ktot Cf c0) * Ktot Cf c0 :=
      mul_le_mul_of_nonneg_right hlam0 hKt.le
    have h2 : 1 / (2 * Ktot Cf c0) * Ktot Cf c0 = 1 / 2 := by
      rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hKt.ne', mul_one, one_div]
    linarith
  obtain ⟨c, hc⟩ : ∃ c : Consts, c = ⟨Cf, Cg, eta, lam⟩ := ⟨_, rfl⟩
  have hcCf : c.Cf = Cf := by rw [hc]
  have hcCg : c.Cg = Cg := by rw [hc]
  have hceta : c.eta = eta := by rw [hc]
  have hclam : c.lam = lam := by rw [hc]
  rw [← hc]
  rw [← hcCf] at hCf0 hCf5 hCg hlamK
  rw [← hcCg] at hCg1 hCg
  rw [← hceta] at hη hη1
  rw [← hclam] at hlam hlam1 hlamK
  refine ⟨?_, ⟨1, one_pos, ?_⟩, fun ε hε => ?_⟩
  · obtain ⟨n0, hn0⟩ := eventually_atTop.1
      ((eventually_beta_ge c hCg1 hη hη1 hlam hlam1).and (eventually_ge_atTop 1))
    refine ⟨n0, fun n hn => ?_⟩
    obtain ⟨hβ, hn1⟩ := hn0 n hn
    refine ⟨measure_Eadm_compl_le c hCf5 hn1, fun Ξ hΞ i => ?_,
      fun i _ => beta_succ_lt c hCg1 hη hη1 hlam hlam1 n i, hβ (hh n) le_rfl⟩
    have hH := hessianBetween_Vpre hn1 c hCf0 hχ hJ hg hphi hCg1 hCg hη hη1 hlam hlam1 hΞ hlamK
      ((i : ℕ) + 1)
    have hV2 : ContDiff ℝ 2 (Vpre c Ξ ((i : ℕ) + 1)) :=
      contDiff_two_of_infty (Gate.contDiff_Vpre c Ξ ((i : ℕ) + 1))
    have heven := Vpre_neg c Ξ ((i : ℕ) + 1)
    exact ⟨hH, fun x hx => lt_of_ne_zero hV2 heven hH hx, meanZero_gibbs hV2 heven hH⟩
  · exact eventually_atTop.1 eventually_log_S0_le
  · exact eventually_atTop.1 (eventually_aa_ge hε)

end SampQueryLB.Dev

end

-- ==================== the statement ====================

section

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology
open SampQueryLB.WarmSLC

theorem solution :
    ForChosenConstants fun c =>
      (∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
        (mu n (Eadm c n)ᶜ ≤
          ENNReal.ofReal (2 * ((hh n : ℝ) + 1) * PP n * Real.exp (-(n : ℝ)))) ∧
        (∀ Ξ ∈ Eadm c n, ∀ i : Lvl n,
          HessianBetween (Vpre c Ξ (i + 1)) 1 2 ∧
          (∀ x, x ≠ 0 → Vpre c Ξ (i + 1) 0 < Vpre c Ξ (i + 1) x) ∧
          MeanZero (gibbs (Vpre c Ξ (i + 1)))) ∧
        (∀ i : ℕ, i < hh n → beta c n (i + 1) < beta c n i) ∧
        (n : ℝ) ^ (-(1 / 16 : ℝ)) ≤ beta c n (hh n)) ∧
      (∃ C : ℝ, 0 < C ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
        Real.log (S n 0) ≤ C * Real.log n ^ ((2 : ℝ) / 3)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
        ∀ (i : Lvl n) (p : Deg n), (n : ℝ) ^ (-ε) ≤ aa n i p) :=
  SampQueryLB.Dev.proposition_4_2_main

end
