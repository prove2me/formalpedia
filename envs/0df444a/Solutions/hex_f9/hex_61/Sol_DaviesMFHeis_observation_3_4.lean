-- Prove2me | solution 1 for DaviesMFHeis.observation_3_4
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T21:39:07.936949+00:00
-- url     : https://prove2.me/submissions/c2ba2ebe-1ea9-4afc-8743-9e6c91bfd0e4

/- Adapted from the Apache-2.0 Formal Papers library and its proof of arXiv:2607.21798v1. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Theorems.hex_f0.hex_5e.Thm_DaviesMFHeis_theorem_3_1
import Theorems.hex_d5.hex_bd.Thm_DaviesMFHeis_proposition_3_13

section

/-!
# Hermitian $\mathfrak{sl}_2$ $*$-Representations, Casimir Sectors, and Ladder Isometries

This module develops the general theory of Hermitian $\mathfrak{sl}_2$ $*$-representations on
complex inner product spaces, their quadratic Casimir operator, simultaneous orthogonal sector
decompositions, normalized ladder isometries, and finite-dimensional spectral branching:

1. **Hermitian $\mathfrak{sl}_2$ $*$-representations (`Sl2StarRep.IsSl2StarRep`)**:
   equivalence with `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm` under Hermiticity of `Sz` and adjointness
   of `Sp` and `Sm`, normal- and anti-normal-ordered identities for `Sl2StarRep.casimirOp`,
   symmetry, commutation with all generators, and positive semidefiniteness.
2. **Joint Casimir and magnetic sectors (`Sl2StarRep.sector`, `Sl2StarRep.casimirSector`)**:
   normalized raising/lowering ladder maps `Sl2StarRep.stepRaiseIsometry`,
   `Sl2StarRep.raiseToTopIsometry`, and `Sl2StarRep.ladderIsometry`, together with $M$-independence
   of matrix elements and restricted traces for operators commuting with `Sz, Sp, Sm`.
3. **Finite-dimensional spectral decomposition and rank-nullity branching**:
   vanishing of invalid `(twoS, twoM)` sectors, pairwise orthogonality of sectors, exhaustion of
   `V` and `casimirSector twoS` by valid sectors, multiplicity formula
   `dim (casimirSector twoS) = (twoS + 1) * dim (sector twoS twoS)`, and the highest-weight
   rank-nullity identity `Sl2StarRep.IsSl2StarRep.finrank_sector_top_add_finrank_eigenspace`.
4. **Spin-$1/2$ Pauli witness (`Sl2StarRep.isSl2StarRep_spinHalf`)**:
   concrete realization on `EuclideanSpace ℂ (Fin 2)` verifying `finrank (sector ... 1 1) = 1`,
   `finrank (sector ... 1 (-1)) = 1`, and `sector ... 0 0 = ⊥`.

## Main declarations

* `Sl2StarRep.IsSl2StarRep`, `Sl2StarRep.casimirOp`: Hermitian $\mathfrak{sl}_2$ $*$-representation
  predicate and quadratic Casimir operator `Sz² + (1 / 2) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)`.
* `Sl2StarRep.IsSl2StarRep.toIsSl2Triple`, `Sl2StarRep.IsSl2StarRep.ofIsSl2Triple`:
  bridge to Mathlib's `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm`.
* `Sl2StarRep.IsSl2StarRep.casimirOp_isSymmetric`, `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sz`,
  `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sp`, `Sl2StarRep.IsSl2StarRep.comm_casimirOp_sm`,
  `Sl2StarRep.IsSl2StarRep.inner_casimirOp_nonneg`: symmetry, centrality, and positivity of
  `casimirOp`.
* `Sl2StarRep.casimirEigenvalue`, `Sl2StarRep.szEigenvalue`, `Sl2StarRep.sector`,
  `Sl2StarRep.casimirSector`, `Sl2StarRep.raiseCoeff`: eigenvalues, joint sectors, and ladder
  normalization constants.
* `Sl2StarRep.IsSl2StarRep.stepRaiseIsometry`, `Sl2StarRep.IsSl2StarRep.raiseToTopIsometry`,
  `Sl2StarRep.IsSl2StarRep.ladderIsometry`: unitary ladder equivalences between `(twoS, twoM)`
  sectors.
* `Sl2StarRep.IsSl2StarRep.ladderIsometry_comm_of_comm`,
  `Sl2StarRep.IsSl2StarRep.inner_ladderIsometry_of_comm`,
  `Sl2StarRep.IsSl2StarRep.trace_restrict_sector_eq_of_comm`:
  spin-$0$ Wigner–Eckart commutation and $M$-independence of inner products and sector traces.
* `Sl2StarRep.IsSl2StarRep.orthogonalFamily_sector`,
  `Sl2StarRep.IsSl2StarRep.sector_eq_bot_of_not_valid`,
  `Sl2StarRep.IsSl2StarRep.iSup_sector_eq_top`,
  `Sl2StarRep.IsSl2StarRep.casimirSector_eq_iSup_sector`,
  `Sl2StarRep.IsSl2StarRep.finrank_casimirSector_eq`,
  `Sl2StarRep.IsSl2StarRep.finrank_sector_top_add_finrank_eigenspace`:
  finite-dimensional spectral decomposition and rank-nullity branching.
* `Sl2StarRep.spinHalfSz`, `Sl2StarRep.spinHalfSp`, `Sl2StarRep.spinHalfSm`,
  `Sl2StarRep.isSl2StarRep_spinHalf`: explicit spin-$1/2$ Pauli realization on
  `EuclideanSpace ℂ (Fin 2)`.
-/

section

open scoped ComplexConjugate InnerProductSpace

namespace Sl2StarRep

section StarRepAndCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A Hermitian $\mathfrak{sl}_2$ $*$-representation on a complex inner product space `V`. -/
structure IsSl2StarRep (Sz Sp Sm : V →ₗ[ℂ] V) : Prop where
  sz_isSymmetric : Sz.IsSymmetric
  sp_adjoint_sm : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ
  comm_sp_sm : Sp ∘ₗ Sm - Sm ∘ₗ Sp = (2 : ℂ) • Sz
  comm_sz_sp : Sz ∘ₗ Sp - Sp ∘ₗ Sz = Sp
  comm_sz_sm : Sz ∘ₗ Sm - Sm ∘ₗ Sz = -Sm

/-- The quadratic Casimir operator `Sz ^ 2 + (1 / 2) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)`. -/
noncomputable def casimirOp {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)

/-- Definitional unfolding of `Sl2StarRep.casimirOp`. -/
theorem casimirOp_def {W : Type*} [AddCommMonoid W] [Module ℂ W] (Sz Sp Sm : W →ₗ[ℂ] W) :
    casimirOp Sz Sp Sm = Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp) := by
  rfl

/-- Pointwise evaluation of `Sl2StarRep.casimirOp`. -/
@[simp, grind =]
theorem casimirOp_apply {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) (v : W) :
    casimirOp Sz Sp Sm v = Sz (Sz v) + (1 / 2 : ℂ) • (Sp (Sm v) + Sm (Sp v)) := by
  rw [casimirOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, sq,
    Module.End.mul_apply]

namespace IsSl2StarRep

variable {Sz Sp Sm : V →ₗ[ℂ] V}

/-- The lowering operator is adjoint to the raising operator: `⟪Sm x, y⟫ = ⟪x, Sp y⟫`. -/
theorem sm_adjoint_sp (h : IsSl2StarRep Sz Sp Sm) (x y : V) : ⟪Sm x, y⟫_ℂ = ⟪x, Sp y⟫_ℂ := by
  calc ⟪Sm x, y⟫_ℂ = (starRingEnd ℂ) ⟪y, Sm x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪Sp y, x⟫_ℂ := by rw [h.sp_adjoint_sm y x]
    _ = ⟪x, Sp y⟫_ℂ := inner_conj_symm _ _

/-- Any `IsSl2StarRep` with `Sz ≠ 0` induces `IsSl2Triple ((2 : ℂ) • Sz) Sp Sm`. -/
theorem toIsSl2Triple (h : IsSl2StarRep Sz Sp Sm) (hsz : Sz ≠ 0) :
    IsSl2Triple ((2 : ℂ) • Sz) Sp Sm where
  h_ne_zero h0 := hsz <| LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h0 v
    simp only [LinearMap.smul_apply, LinearMap.zero_apply] at hv
    exact (smul_eq_zero.mp hv).resolve_left (two_ne_zero' ℂ)
  lie_e_f := by
    rw [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    exact h.comm_sp_sm
  lie_h_e_nsmul := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hv
    rw [LieRing.of_associative_ring_bracket]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul]
    calc (2 : ℂ) • Sz (Sp v) - (2 : ℂ) • Sp (Sz v)
        = (2 : ℂ) • (Sz (Sp v) - Sp (Sz v)) := (smul_sub _ _ _).symm
      _ = (2 : ℂ) • Sp v := by rw [hv]
      _ = (2 • Sp) v := by rw [two_smul, two_smul, LinearMap.add_apply]
  lie_h_f_nsmul := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun h.comm_sz_sm v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hv
    rw [LieRing.of_associative_ring_bracket]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul,
      LinearMap.neg_apply]
    calc (2 : ℂ) • Sz (Sm v) - (2 : ℂ) • Sm (Sz v)
        = (2 : ℂ) • (Sz (Sm v) - Sm (Sz v)) := (smul_sub _ _ _).symm
      _ = (2 : ℂ) • (-Sm v) := by rw [hv]
      _ = (-(2 • Sm)) v := by
          rw [LinearMap.neg_apply, two_smul, two_smul, LinearMap.add_apply]
          abel

/-- Conversely, an `IsSl2Triple` for `((2 : ℂ) • Sz, Sp, Sm)` with Hermitian generators
yields an `IsSl2StarRep`. -/
theorem ofIsSl2Triple (ht : IsSl2Triple ((2 : ℂ) • Sz) Sp Sm)
    (hsz : Sz.IsSymmetric) (hadj : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ) :
    IsSl2StarRep Sz Sp Sm where
  sz_isSymmetric := hsz
  sp_adjoint_sm := hadj
  comm_sp_sm := by
    have he := ht.lie_e_f
    rwa [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp] at he
  comm_sz_sp := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun ht.lie_h_e_nsmul v
    rw [LieRing.of_associative_ring_bracket] at hv
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul] at hv
    have h2 : (2 : ℂ) • (Sz (Sp v) - Sp (Sz v)) = (2 : ℂ) • Sp v := by
      calc (2 : ℂ) • (Sz (Sp v) - Sp (Sz v))
          = (2 : ℂ) • Sz (Sp v) - (2 : ℂ) • Sp (Sz v) := smul_sub _ _ _
        _ = (2 • Sp) v := hv
        _ = (2 : ℂ) • Sp v := by rw [two_smul, two_smul, LinearMap.add_apply]
    calc (Sz ∘ₗ Sp - Sp ∘ₗ Sz) v = ((2 : ℂ)⁻¹ * 2) • (Sz (Sp v) - Sp (Sz v)) := by norm_num
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (Sz (Sp v) - Sp (Sz v))) := by rw [smul_smul]
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sp v) := by rw [h2]
      _ = Sp v := by rw [smul_smul]; norm_num
  comm_sz_sm := LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun ht.lie_h_f_nsmul v
    rw [LieRing.of_associative_ring_bracket] at hv
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul,
      LinearMap.neg_apply] at hv
    have h2 : (2 : ℂ) • (Sz (Sm v) - Sm (Sz v)) = (2 : ℂ) • (-Sm v) := by
      calc (2 : ℂ) • (Sz (Sm v) - Sm (Sz v))
          = (2 : ℂ) • Sz (Sm v) - (2 : ℂ) • Sm (Sz v) := smul_sub _ _ _
        _ = -(2 • Sm) v := hv
        _ = (2 : ℂ) • (-Sm v) := by
            rw [two_smul, two_smul, LinearMap.add_apply]
            abel
    calc (Sz ∘ₗ Sm - Sm ∘ₗ Sz) v = ((2 : ℂ)⁻¹ * 2) • (Sz (Sm v) - Sm (Sz v)) := by norm_num
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (Sz (Sm v) - Sm (Sz v))) := by rw [smul_smul]
      _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • (-Sm v)) := by rw [h2]
      _ = (-Sm) v := by rw [smul_smul]; norm_num

/-- Normal-ordered Casimir identity: `S² = Sz² + Sz + Sm ∘ₗ Sp`. -/
theorem casimirOp_eq_add_comp_sm_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 + Sz + Sm ∘ₗ Sp := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply]
  have hsp : Sp (Sm v) = (2 : ℂ) • Sz v + Sm (Sp v) := eq_add_of_sub_eq hc
  rw [hsp]
  module

/-- Anti-normal-ordered Casimir identity: `S² = Sz² - Sz + Sp ∘ₗ Sm`. -/
theorem casimirOp_eq_sub_comp_sp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 - Sz + Sp ∘ₗ Sm := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply]
  have hsm : Sm (Sp v) = Sp (Sm v) - (2 : ℂ) • Sz v := by
    calc Sm (Sp v) = Sp (Sm v) - (Sp (Sm v) - Sm (Sp v)) := by abel
      _ = Sp (Sm v) - (2 : ℂ) • Sz v := by rw [hc]
  rw [hsm]
  module

/-- The Casimir operator of an `IsSl2StarRep` is symmetric (Hermitian). -/
theorem casimirOp_isSymmetric (h : IsSl2StarRep Sz Sp Sm) :
    (casimirOp Sz Sp Sm).IsSymmetric := by
  intro x y
  simp only [casimirOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [h.sz_isSymmetric (Sz x) y, h.sz_isSymmetric x (Sz y), h.sp_adjoint_sm (Sm x) y,
    h.sm_adjoint_sp x (Sm y), h.sm_adjoint_sp (Sp x) y, h.sp_adjoint_sm x (Sp y),
    map_div₀, map_one, map_ofNat]

/-- `casimirOp` commutes with `Sz`. -/
theorem comm_casimirOp_sz (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sz = Sz ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sz v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 hc1 hc2 ⊢
  have hsp : Sp (Sz v) = Sz (Sp v) - Sp v := by
    calc Sp (Sz v) = Sz (Sp v) - (Sz (Sp v) - Sp (Sz v)) := by abel
      _ = Sz (Sp v) - Sp v := by rw [h1]
  have hsm : Sz (Sm (Sp v)) = Sm (Sz (Sp v)) - Sm (Sp v) := by
    rw [eq_add_of_sub_eq h2]
    abel
  rw [hc2, hc1, map_add, map_add, hsp, map_sub, hsm]

/-- `casimirOp` commutes with `Sp`. -/
theorem comm_casimirOp_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sp = Sp ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sp (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sp v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sp v)) = Sp (Sz (Sz v)) + Sp (Sz v) + Sz (Sp v) := by
    rw [hz1, map_add, eq_add_of_sub_eq h2, hz1]
    abel
  have hsm : Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by
    calc Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (Sp (Sm (Sp v)) - Sm (Sp (Sp v))) := by abel
      _ = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by rw [h3]
  rw [hc2, hc1, map_add, map_add, hz2, hsm]
  module

/-- `casimirOp` commutes with `Sm`. -/
theorem comm_casimirOp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sm = Sm ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sm v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sm v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm (Sm v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.add_apply, sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sm v)) = Sm (Sz (Sz v)) - Sm (Sz v) - Sz (Sm v) := by
    rw [hz1, map_sub, eq_add_of_sub_eq h2, hz1]
    abel
  have hsp : Sp (Sm (Sm v)) = (2 : ℂ) • Sz (Sm v) + Sm (Sp (Sm v)) := eq_add_of_sub_eq h3
  rw [hc2, hc1, map_add, map_sub, hz2, hsp]
  module

/-- The Casimir operator is positive semidefinite: `0 ≤ Re ⟪x, casimirOp x⟫`. -/
theorem inner_casimirOp_nonneg (h : IsSl2StarRep Sz Sp Sm) (x : V) :
    0 ≤ (⟪x, casimirOp Sz Sp Sm x⟫_ℂ).re := by
  have h1 : ⟪x, Sz (Sz x)⟫_ℂ = ((‖Sz x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sz_isSymmetric x (Sz x), inner_self_eq_norm_sq_to_K]; simp
  have h2 : ⟪x, Sp (Sm x)⟫_ℂ = ((‖Sm x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sm_adjoint_sp x (Sm x), inner_self_eq_norm_sq_to_K]; simp
  have h3 : ⟪x, Sm (Sp x)⟫_ℂ = ((‖Sp x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h.sp_adjoint_sm x (Sp x), inner_self_eq_norm_sq_to_K]; simp
  rw [casimirOp_apply, inner_add_right, inner_smul_right, inner_add_right, h1, h2, h3]
  have hcast : (((‖Sz x‖ ^ 2 : ℝ) : ℂ) +
      (1 / 2 : ℂ) * (((‖Sm x‖ ^ 2 : ℝ) : ℂ) + ((‖Sp x‖ ^ 2 : ℝ) : ℂ))) =
      ((‖Sz x‖ ^ 2 + (1 / 2 : ℝ) * (‖Sm x‖ ^ 2 + ‖Sp x‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]
  positivity

end IsSl2StarRep

end StarRepAndCasimir

section SectorAndLadder

/-- The quadratic Casimir eigenvalue `(twoS / 2) * (twoS / 2 + 1)` for `twoS = 2s`. -/
noncomputable def casimirEigenvalue (twoS : ℕ) : ℂ :=
  ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1)

/-- Definitional unfolding of `Sl2StarRep.casimirEigenvalue`. -/
theorem casimirEigenvalue_def (twoS : ℕ) :
    casimirEigenvalue twoS = ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1) := by
  rfl

/-- `casimirEigenvalue` is injective on `ℕ`. -/
theorem casimirEigenvalue_inj : Function.Injective casimirEigenvalue := by
  intro a b hab
  rw [casimirEigenvalue_def, casimirEigenvalue_def] at hab
  rcases mul_eq_zero.mp (by linear_combination 4 * hab :
      ((a : ℂ) - b) * ((a : ℂ) + b + 2) = 0) with hsub | hsum
  · exact Nat.cast_injective (sub_eq_zero.mp hsub)
  · exact absurd (by push_cast; exact hsum : ((a + b + 2 : ℕ) : ℂ) = 0)
      (Nat.cast_ne_zero.mpr (by omega))

/-- The spin-projection eigenvalue `m = twoM / 2` for `twoM = 2m`. -/
noncomputable def szEigenvalue (twoM : ℤ) : ℂ := (twoM : ℂ) / 2

/-- Definitional unfolding of `Sl2StarRep.szEigenvalue`. -/
theorem szEigenvalue_def (twoM : ℤ) : szEigenvalue twoM = (twoM : ℂ) / 2 := by
  rfl

/-- `szEigenvalue` is injective on `ℤ`. -/
theorem szEigenvalue_inj : Function.Injective szEigenvalue := by
  intro a b hab
  have hcast : (a : ℂ) = (b : ℂ) := by
    rw [szEigenvalue_def, szEigenvalue_def] at hab
    linear_combination 2 * hab
  exact Int.cast_injective hcast

/-- The joint `(twoS, twoM)` eigenspace of `casimirOp Sz Sp Sm` and `Sz`. -/
noncomputable def sector {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
    Module.End.eigenspace Sz (szEigenvalue twoM)

/-- Definitional unfolding of `Sl2StarRep.sector`. -/
theorem sector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) :
    sector Sz Sp Sm twoS twoM =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
        Module.End.eigenspace Sz (szEigenvalue twoM) := by
  rfl

/-- Membership characterization for `Sl2StarRep.sector`. -/
@[simp, grind =]
theorem mem_sector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {twoM : ℤ} {v : V} :
    v ∈ sector Sz Sp Sm twoS twoM ↔
      casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v ∧ Sz v = szEigenvalue twoM • v := by
  rw [sector_def, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]

/-- The total-spin Casimir eigenspace for `twoS = 2s`. -/
noncomputable def casimirSector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Sz Sp Sm : V →ₗ[ℂ] V) (twoS : ℕ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS)

/-- Definitional unfolding of `Sl2StarRep.casimirSector`. -/
theorem casimirSector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) := by
  rfl

/-- Membership characterization for `Sl2StarRep.casimirSector`. -/
@[simp, grind =]
theorem mem_casimirSector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {v : V} :
    v ∈ casimirSector Sz Sp Sm twoS ↔ casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v := by
  rw [casimirSector_def, Module.End.mem_eigenspace_iff]

/-- Squared ladder normalization `(s - m)(s + m + 1) = (2s - 2m)(2s + 2m + 2) / 4`. -/
noncomputable def raiseCoeff (twoS : ℕ) (twoM : ℤ) : ℝ :=
  ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4

/-- Definitional unfolding of `Sl2StarRep.raiseCoeff`. -/
theorem raiseCoeff_def (twoS : ℕ) (twoM : ℤ) :
    raiseCoeff twoS twoM = ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4 := by
  rfl

/-- Positivity of `raiseCoeff` for `-(twoS : ℤ) ≤ twoM < twoS`. -/
theorem raiseCoeff_pos {twoS : ℕ} {twoM : ℤ} (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM < (twoS : ℤ)) : 0 < raiseCoeff twoS twoM := by
  rw [raiseCoeff_def]
  have h1 : 0 < (twoS : ℝ) - twoM := by
    have : (twoM : ℝ) < (twoS : ℝ) := by exact_mod_cast hhi
    linarith
  have h2 : 0 < (twoS : ℝ) + twoM + 2 := by
    have : -(twoS : ℝ) ≤ (twoM : ℝ) := by exact_mod_cast hlo
    linarith
  positivity

namespace IsSl2StarRep

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}

private theorem casimirCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS twoM : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 - szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring

private theorem lowerCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 + szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring

/-- `Sp` maps `sector twoS twoM` into `sector twoS (twoM + 2)`. -/
theorem sp_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sp v ∈ sector Sz Sp Sm twoS (twoM + 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sp v
  have hs := LinearMap.congr_fun h.comm_sz_sp v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsp, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module

/-- `Sm` maps `sector twoS twoM` into `sector twoS (twoM - 2)`. -/
theorem sm_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sm v ∈ sector Sz Sp Sm twoS (twoM - 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sm v
  have hs := LinearMap.congr_fun h.comm_sz_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsm : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsm, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module

/-- Action of `Sm ∘ Sp` on `sector twoS twoM`. -/
theorem sm_sp_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sm (Sp v) = ((raiseCoeff twoS twoM : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [casimirCoeff_eq]
  have hsm : Sm (Sp v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v + szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsm]
  module

/-- Action of `Sp ∘ Sm` on `sector twoS twoM`. -/
theorem sp_sm_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sp (Sm v) = ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [lowerCoeff_eq]
  have hsp : Sp (Sm v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v - szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsp]
  module

/-- Squared norm identity `‖Sp v‖² = raiseCoeff twoS twoM * ‖v‖²` on `sector twoS twoM`. -/
theorem norm_sq_sp_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    ‖Sp v‖ ^ 2 = raiseCoeff twoS twoM * ‖v‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  calc ((‖Sp v‖ ^ 2 : ℝ) : ℂ) = ⟪Sp v, Sp v⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
    _ = ⟪v, Sm (Sp v)⟫_ℂ := h.sp_adjoint_sm v (Sp v)
    _ = ((raiseCoeff twoS twoM * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [h.sm_sp_eq_smul_of_mem_sector hv, inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp

/-- Highest-weight characterization: `v ∈ sector twoS twoS ↔ Sp v = 0 ∧ (2 • Sz) v = twoS • v`. -/
theorem mem_sector_top_iff_sp_eq_zero (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {v : V} :
    v ∈ sector Sz Sp Sm twoS (twoS : ℤ) ↔ Sp v = 0 ∧ (2 : ℂ) • Sz v = (twoS : ℂ) • v := by
  constructor
  · intro hv
    have hnorm := h.norm_sq_sp_of_mem_sector hv
    rw [raiseCoeff_def] at hnorm
    norm_num at hnorm
    refine ⟨hnorm, ?_⟩
    rw [(mem_sector_iff.mp hv).2, szEigenvalue_def, smul_smul]
    congr 1
    push_cast
    ring
  · rintro ⟨hsp0, hsz⟩
    have hsz' : Sz v = szEigenvalue (twoS : ℤ) • v := by
      calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
        _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
        _ = (2 : ℂ)⁻¹ • ((twoS : ℂ) • v) := by rw [hsz]
        _ = szEigenvalue (twoS : ℤ) • v := by
            rw [smul_smul, szEigenvalue_def]
            congr 1
            push_cast
            ring
    refine mem_sector_iff.mpr ⟨?_, hsz'⟩
    have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
    rw [hc, hsp0, map_zero, add_zero, hsz', map_smul, hsz', smul_smul, casimirEigenvalue_def,
      szEigenvalue_def]
    push_cast
    module

/-- Single-step normalized raising isometry `sector twoS twoM ≃ₗᵢ[ℂ] sector twoS (twoM + 2)`. -/
noncomputable def stepRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2) :=
  let α : ℝ := Real.sqrt (raiseCoeff twoS twoM)
  { toFun := fun v ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sp v.1, Submodule.smul_mem _ _ (h.sp_mem_sector v.2)⟩
    map_add' := fun u v ↦ Subtype.ext (by simp [map_add, smul_add])
    map_smul' := fun c v ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, RingHom.id_apply, map_smul]
      rw [smul_comm]
    invFun := fun w ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sm w.1, by
      simpa using Submodule.smul_mem (sector Sz Sp Sm twoS (twoM + 2 - 2)) ((α⁻¹ : ℝ) : ℂ)
        (h.sm_mem_sector w.2)⟩
    left_inv := fun v ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      change ((α⁻¹ : ℝ) : ℂ) • Sm (((α⁻¹ : ℝ) : ℂ) • Sp v.1) = v.1
      rw [map_smul, h.sm_sp_eq_smul_of_mem_sector v.2, smul_smul, smul_smul, hcinv, one_smul]
    right_inv := fun w ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      have hsp := h.sp_sm_eq_smul_of_mem_sector w.2
      rw [show twoM + 2 - 2 = twoM by ring] at hsp
      change ((α⁻¹ : ℝ) : ℂ) • Sp (((α⁻¹ : ℝ) : ℂ) • Sm w.1) = w.1
      rw [map_smul, hsp, smul_smul, smul_smul, hcinv, one_smul]
    norm_map' := fun v ↦ by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      change ‖((α⁻¹ : ℝ) : ℂ) • Sp v.1‖ = ‖v.1‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hαpos.le)]
      have hsq : ‖Sp v.1‖ ^ 2 = (α * ‖v.1‖) ^ 2 := by
        rw [h.norm_sq_sp_of_mem_sector v.2, ← hαsq]
        ring
      have hnorm : ‖Sp v.1‖ = α * ‖v.1‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (Sp v.1)), hsq,
          Real.sqrt_sq (mul_nonneg hαpos.le (norm_nonneg v.1))]
      rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hαpos.ne', one_mul] }

/-- Evaluation of `stepRaiseIsometry` in `V`. -/
@[simp, grind =]
theorem coe_stepRaiseIsometry_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    (h.stepRaiseIsometry twoS twoM hlo hhi v : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sp v.1 := by
  rfl

/-- Evaluation of `stepRaiseIsometry.symm` in `V`. -/
@[simp, grind =]
theorem coe_stepRaiseIsometry_symm_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ))
    (w : sector Sz Sp Sm twoS (twoM + 2)) :
    ((h.stepRaiseIsometry twoS twoM hlo hhi).symm w : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sm w.1 := by
  rfl

private noncomputable def sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) : sector Sz Sp Sm twoS m₁ ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS m₂ := by
  subst hm
  exact LinearIsometryEquiv.refl ℂ _

private theorem coe_sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) (v : sector Sz Sp Sm twoS m₁) :
    (sectorCast (Sz := Sz) (Sp := Sp) (Sm := Sm) hm v : V) = (v : V) := by
  subst hm
  rfl

private noncomputable def iterateRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ)
    (twoM : ℤ) : ∀ (k : ℕ), -(twoS : ℤ) ≤ twoM → twoM + 2 * (k : ℤ) ≤ (twoS : ℤ) →
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2 * (k : ℤ))
  | 0, _, _ => sectorCast (by omega)
  | k + 1, hlo, hhi =>
      (h.stepRaiseIsometry twoS twoM hlo (by omega)).trans
        ((iterateRaiseIsometry h twoS (twoM + 2) k (by omega) (by omega)).trans
          (sectorCast (by omega)))

/-- Canonical normalized iterated raising isometry from `sector twoS twoM` to `sector twoS twoS`. -/
noncomputable def raiseToTopIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
  let k : ℕ := ((twoS : ℤ) - twoM).toNat / 2
  have hk : twoM + 2 * (k : ℤ) = (twoS : ℤ) := by rcases hpar with ⟨r, hr⟩; omega
  (iterateRaiseIsometry h twoS twoM k hlo (by omega)).trans (sectorCast hk)

/-- Canonical ladder linear isometry equivalence `sector twoS twoM ≃ₗᵢ[ℂ] sector twoS twoM'`. -/
noncomputable def ladderIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM twoM' : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS twoM' :=
  (h.raiseToTopIsometry twoS twoM hlo hhi hpar).trans
    (h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar').symm

/-- `ladderIsometry` from `twoM` to itself is the identity map. -/
@[simp]
theorem ladderIsometry_self (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    h.ladderIsometry twoS twoM twoM hlo hhi hpar hlo hhi hpar =
      LinearIsometryEquiv.refl ℂ _ := by
  ext v
  simp [ladderIsometry]

private theorem raiseToTopIsometry_step (h : IsSl2StarRep Sz Sp Sm) (d : ℕ) (p : ℤ)
    (hlo : -(d : ℤ) ≤ p) (hhi : p + 2 ≤ d) (hp : Even ((d : ℤ) - p))
    (hp' : Even ((d : ℤ) - (p + 2))) (w : sector Sz Sp Sm d p) :
    h.raiseToTopIsometry d p hlo (by omega) hp w =
      h.raiseToTopIsometry d (p + 2) (by omega) hhi hp'
        (h.stepRaiseIsometry d p hlo (by omega) w) := by
  let k := ((d : ℤ) - (p + 2)).toNat / 2
  have hk : ((d : ℤ) - p).toNat / 2 = k + 1 := by dsimp [k]; omega
  apply Subtype.ext
  simp only [raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
  change (iterateRaiseIsometry h d p (((d : ℤ) - p).toNat / 2) _ _ w : V) =
    (iterateRaiseIsometry h d (p + 2) k _ _ (h.stepRaiseIsometry d p _ _ w) : V)
  have htransport {k₁ k₂ : ℕ} (hk' : k₁ = k₂)
      (hb : p + 2 * (k₁ : ℤ) ≤ d) :
      (iterateRaiseIsometry h d p k₁ hlo hb w : V) =
        (iterateRaiseIsometry h d p k₂ hlo (by omega) w : V) := by
    subst k₂
    rfl
  rw [htransport hk]
  simp only [iterateRaiseIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]

/-- Lowering a normalized ladder vector one weight step from the top-sector identification.
The input can have the top weight, and the output can have the bottom weight. -/
theorem coe_ladderIsometry_top_sub_two_apply (h : IsSl2StarRep Sz Sp Sm) (d : ℕ) (m : ℤ)
    (hlo : -(d : ℤ) < m) (hhi : m ≤ d) (hpar : Even ((d : ℤ) - m))
    (v : sector Sz Sp Sm d d) :
    (h.ladderIsometry d d (m - 2) (by omega) le_rfl (by simp)
      (by obtain ⟨r, hr⟩ := hpar; omega) (by omega)
      (by obtain ⟨r, hr⟩ := hpar; exact ⟨r + 1, by omega⟩) v : V) =
      (((Real.sqrt (raiseCoeff d (m - 2)))⁻¹ : ℝ) : ℂ) •
        Sm (h.ladderIsometry d d m (by omega) le_rfl (by simp) hlo.le hhi hpar v : V) := by
  obtain ⟨p, rfl⟩ : ∃ p : ℤ, m = p + 2 := ⟨m - 2, by omega⟩
  have hl : -(d : ℤ) ≤ p := by obtain ⟨r, hr⟩ := hpar; omega
  have hp : Even ((d : ℤ) - p) := by obtain ⟨r, hr⟩ := hpar; exact ⟨r + 1, by omega⟩
  let x := h.ladderIsometry d d p (by omega) le_rfl (by simp) hl (by omega) hp v
  let y := h.ladderIsometry d d (p + 2) (by omega) le_rfl (by simp) hlo.le hhi hpar v
  have hstep : h.stepRaiseIsometry d p hl (by omega) x = y := by
    apply (h.raiseToTopIsometry d (p + 2) hlo.le hhi hpar).injective
    rw [← h.raiseToTopIsometry_step d p hl hhi hp hpar x]
    simp [x, y, ladderIsometry]
  have hx : x = (h.stepRaiseIsometry d p hl (by omega)).symm y := by
    rw [← hstep, LinearIsometryEquiv.symm_apply_apply]
  have hcast (q : ℤ) (hq : q = p) (hlq : -(d : ℤ) ≤ q) (hhq : q ≤ d)
      (hpq : Even ((d : ℤ) - q)) :
      (h.ladderIsometry d d q (by omega) le_rfl (by simp) hlq hhq hpq v : V) = (x : V) := by
    subst q
    rfl
  rw [hcast (p + 2 - 2) (by omega), hx, coe_stepRaiseIsometry_symm_apply, add_sub_cancel_right]

section InvariantOperator

variable {E : V →ₗ[ℂ] V}

/-- An operator commuting with `Sz, Sp, Sm` commutes with `casimirOp Sz Sp Sm`. -/
theorem comm_casimirOp_of_comm (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E)
    (hEm : E ∘ₗ Sm = Sm ∘ₗ E) :
    E ∘ₗ casimirOp Sz Sp Sm = casimirOp Sz Sp Sm ∘ₗ E := by
  ext v
  have hz := LinearMap.congr_fun hEz v
  have hzz := LinearMap.congr_fun hEz (Sz v)
  have hp := LinearMap.congr_fun hEp (Sm v)
  have hm := LinearMap.congr_fun hEm (Sp v)
  have hp' := LinearMap.congr_fun hEp v
  have hm' := LinearMap.congr_fun hEm v
  simp only [LinearMap.comp_apply] at hz hzz hp hm hp' hm' ⊢
  simp only [casimirOp_apply, map_add, map_smul, hzz, hz, hp, hm, hp', hm']

/-- An operator commuting with `Sz, Sp, Sm` preserves every `(twoS, twoM)` sector. -/
theorem mem_sector_map_of_comm (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E)
    (hEm : E ∘ₗ Sm = Sm ∘ₗ E) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : E v ∈ sector Sz Sp Sm twoS twoM := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun (comm_casimirOp_of_comm hEz hEp hEm) v
  have hz := LinearMap.congr_fun hEz v
  simp only [LinearMap.comp_apply] at hc hz
  exact mem_sector_iff.mpr ⟨by rw [← hc, hcas, map_smul], by rw [← hz, hsz, map_smul]⟩

private theorem iterateRaiseIsometry_comm_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    (twoS : ℕ) (twoM : ℤ) (k : ℕ) (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM + 2 * (k : ℤ) ≤ (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    E (iterateRaiseIsometry h twoS twoM k hlo hhi v : V) =
      (iterateRaiseIsometry h twoS twoM k hlo hhi
        ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
  induction k generalizing twoM with
  | zero => simp only [iterateRaiseIsometry, coe_sectorCast]
  | succ k ih =>
      simp only [iterateRaiseIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
      have hstep : E (h.stepRaiseIsometry twoS twoM hlo (by omega) v : V) =
          (h.stepRaiseIsometry twoS twoM hlo (by omega)
            ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
        have hp := LinearMap.congr_fun hEp v.1
        simp only [LinearMap.comp_apply] at hp
        simp only [coe_stepRaiseIsometry_apply, map_smul, hp]
      rw [ih (twoM + 2) (by omega) (by omega) _]
      congr 1
      congr 1
      exact Subtype.ext hstep

/-- **Spin-$0$ Wigner–Eckart commutation**: `ladderIsometry` commutes with any invariant `E`. -/
theorem ladderIsometry_comm_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM'))
    (v : sector Sz Sp Sm twoS twoM) :
    E (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' v : V) =
      (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar'
        ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
  let Φ := h.raiseToTopIsometry twoS twoM hlo hhi hpar
  let Ψ := h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar'
  have hΦ : E (Φ v : V) = (Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ : V) := by
    simp only [Φ, raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
    exact iterateRaiseIsometry_comm_of_comm h hEz hEp hEm twoS twoM _ hlo _ v
  let w : sector Sz Sp Sm twoS twoM' := Ψ.symm (Φ v)
  have hΨ : E (Ψ w : V) = (Ψ ⟨E w.1, mem_sector_map_of_comm hEz hEp hEm w.2⟩ : V) := by
    simp only [Ψ, raiseToTopIsometry, LinearIsometryEquiv.trans_apply, coe_sectorCast]
    exact iterateRaiseIsometry_comm_of_comm h hEz hEp hEm twoS twoM' _ hlo' _ w
  have h_eq : Ψ ⟨E w.1, mem_sector_map_of_comm hEz hEp hEm w.2⟩ =
      Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩ :=
    Subtype.ext (by rw [← hΨ, show Ψ w = Φ v from Ψ.apply_symm_apply (Φ v), hΦ])
  have h_symm := congrArg Ψ.symm h_eq
  rw [Ψ.symm_apply_apply] at h_symm
  change E (w : V) = (Ψ.symm (Φ ⟨E v.1, mem_sector_map_of_comm hEz hEp hEm v.2⟩) : V)
  exact congrArg Subtype.val h_symm

/-- **$M$-independence of matrix elements** for spin-$0$ invariant operators. -/
theorem inner_ladderIsometry_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM'))
    (x y : sector Sz Sp Sm twoS twoM) :
    ⟪(h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' x : V),
        E (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar' y : V)⟫_ℂ =
      ⟪(x : V), E (y : V)⟫_ℂ := by
  let Φ := h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar'
  rw [h.ladderIsometry_comm_of_comm hEz hEp hEm hlo hhi hpar hlo' hhi' hpar' y]
  exact Φ.inner_map_map x ⟨E y.1, mem_sector_map_of_comm hEz hEp hEm y.2⟩

/-- **$M$-independence of sector traces** for spin-$0$ invariant operators. -/
theorem trace_restrict_sector_eq_of_comm (h : IsSl2StarRep Sz Sp Sm)
    (hEz : E ∘ₗ Sz = Sz ∘ₗ E) (hEp : E ∘ₗ Sp = Sp ∘ₗ E) (hEm : E ∘ₗ Sm = Sm ∘ₗ E)
    {twoS : ℕ} {twoM twoM' : ℤ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    LinearMap.trace ℂ (sector Sz Sp Sm twoS twoM)
        (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) =
      LinearMap.trace ℂ (sector Sz Sp Sm twoS twoM')
        (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) := by
  let Φ := (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar').toLinearEquiv
  have hconj : E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv) =
      Φ.conj (E.restrict (fun _ hv ↦ mem_sector_map_of_comm hEz hEp hEm hv)) := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    have hc := h.ladderIsometry_comm_of_comm hEz hEp hEm hlo hhi hpar hlo' hhi' hpar' (Φ.symm x)
    have hΦ : (h.ladderIsometry twoS twoM twoM' hlo hhi hpar hlo' hhi' hpar') (Φ.symm x) = x :=
      Φ.apply_symm_apply x
    rw [hΦ] at hc
    simpa [Φ, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.restrict_apply] using hc
  rw [hconj, LinearMap.trace_conj']

end InvariantOperator

section FiniteDimensionalSpectrum

private theorem exists_twoS_twoM_of_hasJointEigenvector [FiniteDimensional ℂ V]
    (h : IsSl2StarRep Sz Sp Sm) {c μ : ℂ} {v : V} (hv0 : v ≠ 0)
    (hc : casimirOp Sz Sp Sm v = c • v) (hμ : Sz v = μ • v) :
    ∃ (twoS : ℕ) (twoM : ℤ),
      -(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM) ∧
        c = casimirEigenvalue twoS ∧ μ = szEigenvalue twoM := by
  let cR : ℝ := c.re
  let μR : ℝ := μ.re
  have hce : (cR : ℂ) = c :=
    Complex.conj_eq_iff_re.mp (h.casimirOp_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hc, hv0⟩))
  have hμe : (μR : ℂ) = μ :=
    Complex.conj_eq_iff_re.mp (h.sz_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hμ, hv0⟩))
  have hcas_sp : ∀ k : ℕ, casimirOp Sz Sp Sm ((Sp ^ k) v) = c • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hc
    | succ k ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sp ((Sp ^ k) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sp : ∀ k : ℕ, Sz ((Sp ^ k) v) = (μ + k) • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hμ
    | succ k ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sp ((Sp ^ k) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
        have hsp : Sz (Sp ((Sp ^ k) v)) = Sp (Sz ((Sp ^ k) v)) + Sp ((Sp ^ k) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsp, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hcas_sm : ∀ l : ℕ, casimirOp Sz Sp Sm ((Sm ^ l) v) = c • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hc
    | succ l ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sm ((Sm ^ l) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sm : ∀ l : ℕ, Sz ((Sm ^ l) v) = (μ - l) • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hμ
    | succ l ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sm ((Sm ^ l) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hs
        have hsm : Sz (Sm ((Sm ^ l) v)) = Sm (Sz ((Sm ^ l) v)) - Sm ((Sm ^ l) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsm, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hex_sp : ∃ k : ℕ, (Sp ^ k) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (add_left_cancel hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + i) hinj
      (fun i ↦ (Sp ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sp i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  have hex_sm : ∃ l : ℕ, (Sm ^ l) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (sub_right_injective hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - i) hinj
      (fun i ↦ (Sm ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sm i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  obtain ⟨k, hk_ne, hk_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sp
  obtain ⟨l, hl_ne, hl_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sm
  let vtop := (Sp ^ k) v
  let vbot := (Sm ^ l) v
  have hsp_vtop : Sp vtop = 0 := by simpa [vtop, pow_succ', Module.End.mul_apply] using hk_z
  have hsm_vbot : Sm vbot = 0 := by simpa [vbot, pow_succ', Module.End.mul_apply] using hl_z
  have htop_c : cR = (μR + k) * (μR + k + 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp vtop
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hcas
    rw [hcas_sp k, hsp_vtop, map_zero, add_zero, hsz_sp k, map_smul, hsz_sp k, smul_smul] at hcas
    have h0 : (c - ((μ + k) * (μ + k) + (μ + k))) • vtop = 0 := by
      rw [sub_smul, add_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hk_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR + k) * (μR + k) + (μR + k)) : ℝ) : ℂ) = 0)]
  have hbot_c : cR = (μR - l) * (μR - l - 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm vbot
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      sq, Module.End.mul_apply] at hcas
    rw [hcas_sm l, hsm_vbot, map_zero, add_zero, hsz_sm l, map_smul, hsz_sm l, smul_smul] at hcas
    have h0 : (c - ((μ - l) * (μ - l) - (μ - l))) • vbot = 0 := by
      rw [sub_smul, sub_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hl_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR - l) * (μR - l) - (μR - l)) : ℝ) : ℂ) = 0)]
  have hs_nonneg : 0 ≤ μR + k := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vtop
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsp_vtop,
      map_zero, sub_zero] at hc
    have hnorm : ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ⟪Sm vtop, Sm vtop⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vtop, (2 : ℂ) • Sz vtop⟫_ℂ := by rw [h.sm_adjoint_sp, hc]
        _ = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sp k, smul_smul, inner_smul_right, ← hμe, inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vtop‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk_ne)
    nlinarith [sq_nonneg ‖Sm vtop‖]
  have hb_nonpos : μR - l ≤ 0 := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vbot
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsm_vbot,
      map_zero, zero_sub] at hc
    have hsmsp : Sm (Sp vbot) = -((2 : ℂ) • Sz vbot) := by
      rw [← neg_neg (Sm (Sp vbot)), hc]
    have hnorm : ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ⟪Sp vbot, Sp vbot⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vbot, -((2 : ℂ) • Sz vbot)⟫_ℂ := by rw [h.sp_adjoint_sm, hsmsp]
        _ = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sm l, inner_neg_right, smul_smul, inner_smul_right, ← hμe,
              inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vbot‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hl_ne)
    nlinarith [sq_nonneg ‖Sp vbot‖]
  have hs_eq_b : μR + k = -(μR - l) := by
    rcases mul_eq_zero.mp (by nlinarith [htop_c, hbot_c] :
      ((μR + k) - (-(μR - l))) * ((μR + k) + (-(μR - l)) + 1) = 0) with h0 | h1 <;> linarith
  refine ⟨k + l, (l : ℤ) - k, by omega, by omega, ⟨k, by omega⟩, ?_, ?_⟩
  · rw [← hce, htop_c, casimirEigenvalue_def,
      show μR + k = ((k + l : ℕ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    ring
  · rw [← hμe, szEigenvalue_def,
      show μR = (((l : ℤ) - k : ℤ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    rfl

/-- Distinct `(twoS, twoM)` sectors are pairwise orthogonal. -/
theorem orthogonalFamily_sector (h : IsSl2StarRep Sz Sp Sm) :
    OrthogonalFamily ℂ (fun p : ℕ × ℤ ↦ sector Sz Sp Sm p.1 p.2)
      (fun p ↦ (sector Sz Sp Sm p.1 p.2).subtypeₗᵢ) := by
  intro p q hpq x y
  rcases mem_sector_iff.mp x.2 with ⟨hxc, hxz⟩
  rcases mem_sector_iff.mp y.2 with ⟨hyc, hyz⟩
  by_cases hS : p.1 = q.1
  · exact h.sz_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hpq (Prod.ext hS (szEigenvalue_inj h')))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxz⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyz⟩
  · exact h.casimirOp_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hS (casimirEigenvalue_inj h'))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxc⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyc⟩

variable [FiniteDimensional ℂ V]

/-- Invalid `(twoS, twoM)` pairs give `sector = ⊥`. -/
theorem sector_eq_bot_of_not_valid (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ}
    (hbad : ¬ (-(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM))) :
    sector Sz Sp Sm twoS twoM = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  obtain ⟨twoS', twoM', hlo', hhi', hpar', hc', hμ'⟩ :=
    exists_twoS_twoM_of_hasJointEigenvector h hv0 hcas hsz
  obtain rfl := casimirEigenvalue_inj hc'
  obtain rfl := szEigenvalue_inj hμ'
  exact hbad ⟨hlo', hhi', hpar'⟩

/-- Simultaneous spectral decomposition: the `(twoS, twoM)` sectors span all of `V`. -/
theorem iSup_sector_eq_top (h : IsSl2StarRep Sz Sp Sm) :
    ⨆ p : ℕ × ℤ, sector Sz Sp Sm p.1 p.2 = ⊤ := by
  have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
  have htop := h.casimirOp_isSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
    h.sz_isSymmetric hcomm
  rw [eq_top_iff, ← htop]
  refine iSup₂_le fun c μ ↦ ?_
  intro w ⟨hwc, hwμ⟩
  by_cases hw0 : w = 0
  · subst hw0; exact zero_mem _
  obtain ⟨twoS, twoM, _, _, _, rfl, rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
    (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
  exact Submodule.mem_iSup_of_mem (twoS, twoM) (mem_sector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩)

/-- Every `casimirSector twoS` decomposes orthogonally over its `twoS + 1` magnetic sectors. -/
theorem casimirSector_eq_iSup_sector (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      ⨆ k : Fin (twoS + 1), sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS) := by
  apply le_antisymm
  · have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
    have hsp := h.sz_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute
      (α := casimirEigenvalue twoS) hcomm
    rw [casimirSector_def, ← hsp]
    refine iSup_le fun μ ↦ ?_
    intro w ⟨hwc, hwμ⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    obtain ⟨twoS', twoM, _, _, hpar, hcas', rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
      (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
    obtain rfl := casimirEigenvalue_inj hcas'
    rcases hpar with ⟨r, hr⟩
    have hk_lt : ((twoS : ℤ) - r).toNat < twoS + 1 := by omega
    refine Submodule.mem_iSup_of_mem ⟨((twoS : ℤ) - r).toNat, hk_lt⟩ ?_
    rw [show 2 * (((⟨((twoS : ℤ) - r).toNat, hk_lt⟩ : Fin (twoS + 1)) : ℤ)) - twoS = twoM by
      simp only; omega]
    exact mem_sector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩
  · exact iSup_le fun _ _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1

/-- Dimension of `casimirSector twoS`: `(twoS + 1)` times the highest-weight multiplicity. -/
theorem finrank_casimirSector_eq (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (casimirSector Sz Sp Sm twoS) =
      (twoS + 1) * Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) := by
  let S_fin : Fin (twoS + 1) → Submodule ℂ V := fun k ↦ sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS)
  let U := casimirSector Sz Sp Sm twoS
  let S_sub : Fin (twoS + 1) → Submodule ℂ U := fun k ↦ (S_fin k).comap U.subtype
  have hle : ∀ k, S_fin k ≤ U := fun k _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
  have horth : OrthogonalFamily ℂ (fun k ↦ ↥(S_sub k)) (fun k ↦ (S_sub k).subtypeₗᵢ) :=
    fun i j hij x y ↦ h.orthogonalFamily_sector (i := (twoS, 2 * (i : ℤ) - twoS))
      (j := (twoS, 2 * (j : ℤ) - twoS))
      (fun heq ↦ hij (Fin.ext (by simp only [Prod.mk.injEq, true_and] at heq; omega)))
      ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
  have hsup : ⨆ k, S_sub k = ⊤ := by
    rw [← (Submodule.map_injective_of_injective U.injective_subtype).eq_iff, Submodule.map_top,
      Submodule.range_subtype, Submodule.map_iSup]
    simp_rw [S_sub, Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right (hle _)]
    exact (h.casimirSector_eq_iSup_sector twoS).symm
  have hint : DirectSum.IsInternal S_sub :=
    horth.isInternal_iff.mpr (by rw [hsup, Submodule.top_orthogonal_eq_bot])
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap S_sub) hint).finrank_eq,
    (DirectSum.linearEquivFunOnFintype ℂ (Fin (twoS + 1)) fun k ↦ S_sub k).finrank_eq,
    Module.finrank_pi_fintype]
  have hterm : ∀ k : Fin (twoS + 1),
      Module.finrank ℂ (S_sub k) = Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) :=
    fun k ↦ by
      have heq : (S_sub k) ≃ₗ[ℂ] S_fin k := LinearEquiv.ofBijective
        ((U.subtype.comp (S_sub k).subtype).codRestrict (S_fin k) fun x ↦ x.2)
        ⟨fun a b hab ↦ by
           have hval := congrArg (Subtype.val : ↥(S_fin k) → V) hab
           exact Subtype.ext (Subtype.ext hval),
         fun y ↦ ⟨⟨⟨y.1, hle k y.2⟩, y.2⟩, Subtype.ext rfl⟩⟩
      rw [heq.finrank_eq]
      exact (h.raiseToTopIsometry twoS (2 * (k : ℤ) - twoS) (by omega) (by omega)
        ⟨(twoS : ℤ) - (k : ℤ), by omega⟩).toLinearEquiv.finrank_eq
  simp [hterm]

/-- Rank-nullity branching identity for any finite-dimensional `IsSl2StarRep`. -/
theorem finrank_sector_top_add_finrank_eigenspace (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) +
        Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)) =
      Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)) := by
  let W0 := Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)
  let W2 := Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)
  have hW_iff : ∀ (m : ℤ) (v : V),
      v ∈ Module.End.eigenspace ((2 : ℂ) • Sz) (m : ℂ) ↔ Sz v = szEigenvalue m • v :=
    fun m v ↦ by
      rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, szEigenvalue_def]
      constructor <;> intro hv
      · calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
          _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
          _ = (2 : ℂ)⁻¹ • ((m : ℂ) • v) := by rw [hv]
          _ = ((m : ℂ) / 2) • v := by rw [smul_smul]; congr 1; ring
      · rw [hv, smul_smul]
        congr 1
        ring
  have hW0_iff : ∀ v : V, v ∈ W0 ↔ Sz v = szEigenvalue (twoS : ℤ) • v := fun v ↦ by
    simpa [W0] using hW_iff (twoS : ℤ) v
  have hW2_iff : ∀ v : V, v ∈ W2 ↔ Sz v = szEigenvalue ((twoS : ℤ) + 2) • v := fun v ↦ by
    simpa [W2] using hW_iff ((twoS : ℤ) + 2) v
  have hsp_mem : ∀ v ∈ W0, Sp v ∈ W2 := fun v hv ↦ by
    rw [hW2_iff]
    have hs := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
    have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
    rw [hsp, (hW0_iff v).mp hv, map_smul, szEigenvalue_def, szEigenvalue_def]
    push_cast
    module
  let f : W0 →ₗ[ℂ] W2 := (Sp.comp W0.subtype).codRestrict W2 (fun v ↦ hsp_mem v.1 v.2)
  have hker : LinearMap.ker f ≃ₗ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.1.1, (h.mem_sector_top_iff_sp_eq_zero).mpr
          ⟨congrArg Subtype.val (LinearMap.mem_ker.mp x.2),
            Module.End.mem_eigenspace_iff.mp x.1.2⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab)),
       fun y ↦ by
         obtain ⟨hsp0, hsz⟩ := (h.mem_sector_top_iff_sp_eq_zero).mp y.2
         exact ⟨⟨⟨y.1, Module.End.mem_eigenspace_iff.mpr hsz⟩,
           LinearMap.mem_ker.mpr (Subtype.ext hsp0)⟩, Subtype.ext rfl⟩⟩
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw2⟩ _
    have hcomm : Commute Sz (casimirOp Sz Sp Sm) := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← h.comm_casimirOp_sz]
    have hspan : w ∈ ⨆ c : ℂ, Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
        Module.End.eigenspace (casimirOp Sz Sp Sm) c := by
      rw [h.casimirOp_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute hcomm]
      exact Module.End.mem_eigenspace_iff.mpr ((hW2_iff w).mp hw2)
    have hex : ∃ u0 ∈ W0, Sp u0 = w := by
      refine Submodule.iSup_induction
        (fun c : ℂ ↦ Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
          Module.End.eigenspace (casimirOp Sz Sp Sm) c)
        (motive := fun z ↦ ∃ u0 ∈ W0, Sp u0 = z) hspan ?_ ⟨0, zero_mem _, map_zero _⟩
        fun a b ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩ ↦ ⟨u1 + u2, add_mem hu1 hu2, by rw [map_add, h1, h2]⟩
      rintro c z ⟨hzs, hzc⟩
      by_cases hz0 : z = 0
      · subst hz0; exact ⟨0, zero_mem _, map_zero _⟩
      obtain ⟨twoS', twoM', hlo', hhi', _, hcas', hμ'⟩ :=
        exists_twoS_twoM_of_hasJointEigenvector h hz0
          (Module.End.mem_eigenspace_iff.mp hzc) (Module.End.mem_eigenspace_iff.mp hzs)
      have hm : twoM' = (twoS : ℤ) + 2 := (szEigenvalue_inj hμ').symm
      subst hm
      have hz_sec : z ∈ sector Sz Sp Sm twoS' ((twoS : ℤ) + 2) := mem_sector_iff.mpr
        ⟨by rw [← hcas']; exact Module.End.mem_eigenspace_iff.mp hzc,
         Module.End.mem_eigenspace_iff.mp hzs⟩
      let x := (h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).symm ⟨z, hz_sec⟩
      have hx := congrArg Subtype.val
        ((h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).apply_symm_apply ⟨z, hz_sec⟩)
      rw [coe_stepRaiseIsometry_apply] at hx
      let α := Real.sqrt (raiseCoeff twoS' (twoS : ℤ))
      refine ⟨((α⁻¹ : ℝ) : ℂ) • x.1,
        Submodule.smul_mem _ _ ((hW0_iff _).mpr (mem_sector_iff.mp x.2).2), ?_⟩
      rw [map_smul, hx]
    obtain ⟨u0, hu0, rfl⟩ := hex
    exact ⟨⟨u0, hu0⟩, Subtype.ext rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, hker.finrank_eq] at hrn
  dsimp only [W0, W2] at hrn
  omega

end FiniteDimensionalSpectrum

end IsSl2StarRep

end SectorAndLadder

section SpinHalfWitness

/-- Spin-`z` Pauli generator `(1 / 2) σ_z` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSz :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `Sl2StarRep.spinHalfSz`. -/
theorem spinHalfSz_def :
    (spinHalfSz : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSz`. -/
@[simp, grind =]
theorem spinHalfSz_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSz v i = if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl

/-- Raising Pauli generator `σ_+` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSp :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfSp`. -/
theorem spinHalfSp_def :
    (spinHalfSp : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSp`. -/
@[simp, grind =]
theorem spinHalfSp_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSp v i = if i = 0 then v 1 else 0 := by
  rfl

/-- Lowering Pauli generator `σ_-` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def spinHalfSm :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfSm`. -/
theorem spinHalfSm_def :
    (spinHalfSm : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfSm`. -/
@[simp, grind =]
theorem spinHalfSm_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSm v i = if i = 1 then v 0 else 0 := by
  rfl

/-- Non-vacuity witness: the spin-`1/2` Pauli operators on `EuclideanSpace ℂ (Fin 2)` satisfy
`Sl2StarRep.IsSl2StarRep`. -/
theorem isSl2StarRep_spinHalf : IsSl2StarRep spinHalfSz spinHalfSp spinHalfSm where
  sz_isSymmetric x y := by
    simp only [PiLp.inner_apply, spinHalfSz_apply, Fin.isValue, one_div, neg_mul,
      RCLike.inner_apply, Fin.sum_univ_two, ↓reduceIte, map_mul, map_inv₀, one_ne_zero, map_neg,
      mul_neg, ite_mul, map_ofNat]
    ring
  sp_adjoint_sm x y := by
    simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  comm_sp_sm := by
    ext v i
    fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  comm_sz_sp := by
    ext v i
    (fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply]); ring
  comm_sz_sm := by
    ext v i
    (fin_cases i <;> simp [LinearMap.sub_apply, LinearMap.comp_apply]); ring

/-- The spin-`1/2` generator `spinHalfSz` is nonzero. -/
theorem spinHalfSz_ne_zero : spinHalfSz ≠ 0 := by
  intro h0
  have h := LinearMap.congr_fun h0 (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  have h00 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
  simp [EuclideanSpace.basisFun_apply] at h00

/-- The Casimir operator of the spin-`1/2` Pauli representation equals `(3 / 4) • id`. -/
@[simp]
theorem casimirOp_spinHalf :
    casimirOp spinHalfSz spinHalfSp spinHalfSm = (3 / 4 : ℂ) • LinearMap.id := by
  ext v i
  fin_cases i <;> simp <;> ring

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 1 1` has dimension `1`. -/
theorem finrank_sector_spinHalf_one_one :
    Module.finrank ℂ (sector spinHalfSz spinHalfSp spinHalfSm 1 1) = 1 := by
  have hmem : ∀ v : EuclideanSpace ℂ (Fin 2),
      v ∈ sector spinHalfSz spinHalfSp spinHalfSm 1 1 ↔ v 1 = 0 := fun v ↦ by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      isSl2StarRep_spinHalf.mem_sector_top_iff_sp_eq_zero, PiLp.ext_iff, PiLp.ext_iff]
    simp only [Fin.forall_fin_two, spinHalfSp_apply, PiLp.smul_apply,
      spinHalfSz_apply, smul_eq_mul, Fin.isValue]
    constructor
    · rintro ⟨⟨h0, _⟩, _⟩; simpa using h0
    · intro h1; simp [h1]
  let e : sector spinHalfSz spinHalfSp spinHalfSm 1 1 ≃ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨WithLp.toLp 2 ![c, 0], (hmem _).mpr rfl⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun i ↦ by
        fin_cases i <;> simp [(hmem v.1).mp v.2]
      right_inv := fun c ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 1 (-1)` has dimension `1`. -/
theorem finrank_sector_spinHalf_one_neg_one :
    Module.finrank ℂ (sector spinHalfSz spinHalfSp spinHalfSm 1 (-1)) = 1 := by
  have heq := (isSl2StarRep_spinHalf.stepRaiseIsometry 1 (-1) (by omega) (by omega)).toLinearEquiv
  rw [heq.finrank_eq]
  exact finrank_sector_spinHalf_one_one

/-- In the spin-`1/2` witness on `EuclideanSpace ℂ (Fin 2)`, `sector 0 0` is trivial (`⊥`). -/
theorem sector_spinHalf_zero_zero :
    sector spinHalfSz spinHalfSp spinHalfSm 0 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hcas := (mem_sector_iff.mp hv).1
  rw [casimirOp_spinHalf, LinearMap.smul_apply, LinearMap.id_apply, casimirEigenvalue_def] at hcas
  norm_num at hcas
  exact hcas

end SpinHalfWitness

end Sl2StarRep

end

section

/-! # Spin commutation relations on the mission's qubit space -/

namespace DaviesPort

open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}

private def tensorMatrix (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)

private theorem tensorMatrix_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]

private theorem siteOp_as_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensorMatrix (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensorMatrix, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]

theorem siteOp_mul (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

theorem siteOp_commute {i j : Fin n} (h : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    Commute (siteOp i A) (siteOp j B) := by
  change _ * _ = _ * _
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext k
  by_cases hk : k = i <;> by_cases hk' : k = j <;> simp_all

private theorem total_commutator (a b c : Fin 3)
    (h : pauli a * pauli b - pauli b * pauli a = (2 * Complex.I) • pauli c) :
    Stot n a * Stot n b - Stot n b * Stot n a = Complex.I • Stot n c := by
  have localRel (i j : Fin n) :
      pauliAt i a * pauliAt j b - pauliAt j b * pauliAt i a =
      if i = j then (2 * Complex.I) • pauliAt i c else 0 := by
    change siteOp i _ * siteOp j _ - siteOp j _ * siteOp i _ = _
    by_cases he : i = j
    · subst j
      rw [if_pos rfl, siteOp_mul, siteOp_mul]
      ext x y
      have hxy := congrFun (congrFun h (x i)) (y i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
      simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp_all
    · rw [if_neg he, sub_eq_zero]
      exact (siteOp_commute he _ _).eq
  have hsum : (∑ i, pauliAt i a) * (∑ j, pauliAt j b) -
      (∑ j, pauliAt j b) * (∑ i, pauliAt i a) = (2 * Complex.I) • ∑ i : Fin n, pauliAt i c := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i ↦ pauliAt i a * pauliAt j b)]
    simp only [← Finset.sum_sub_distrib, localRel, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.smul_sum]
  simp only [Stot, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hsum, smul_smul]
  congr 1
  ring

/-- The three commutators of the physical half-Pauli total spins. -/
theorem Stot_commutators (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    X * Y - Y * X = Complex.I • Z ∧ Y * Z - Z * Y = Complex.I • X ∧
      Z * X - X * Z = Complex.I • Y := by
  dsimp only
  refine ⟨total_commutator _ _ _ ?_, total_commutator _ _ _ ?_, total_commutator _ _ _ ?_⟩
  all_goals ext x y; cases x <;> cases y <;>
    norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc] <;> ring

end DaviesPort

end

section

/-! # Local half-Pauli algebra for the longitudinal trial observable -/

namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}

theorem spinAt_eq_half (i : Fin n) (a : Fin 3) :
    spinAt i a = (1 / 2 : ℂ) • pauliAt i a := by
  ext x y
  simp only [spinAt, siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem localSpin_hermitian (i : Fin n) (a : Fin 3) : (spinAt i a).IsHermitian := by
  rw [spinAt_eq_half]
  exact (pauliAt_isHermitian i a).smul (by simp [IsSelfAdjoint])


end DaviesMissionPort

end

section

/-! # The physical magnetization variance is one third of the Casimir expectation -/

namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis

private theorem casimir_commutes_first {M : Type*} [Ring M] [Algebra ℂ M] (X Y Z : M)
    (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  apply sub_eq_zero.mp
  calc
    _ = -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) +
        Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
    _ = 0 := by rw [hxy, hzx]; simp only [mul_smul_comm, smul_mul_assoc]; abel

/-- The total-spin Casimir commutes with every total spin component. -/
theorem casimir_commutes (n : ℕ) (a : Fin 3) : Commute (S2tot n) (Stot n a) := by
  obtain ⟨hxy, hyz, hzx⟩ := Stot_commutators n
  rw [S2tot, Fin.sum_univ_three]
  simp only [← pow_two]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact casimir_commutes_first _ _ _ hxy hzx
  · rw [add_assoc, add_comm ((Stot n 0) ^ 2)]
    exact casimir_commutes_first _ _ _ hyz hxy
  · rw [add_comm (_ + _) ((Stot n 2) ^ 2), ← add_assoc]
    exact casimir_commutes_first _ _ _ hzx hyz


end DaviesPort

end

namespace HeisenbergPort
open Matrix
variable {d : Type} [Fintype d] [DecidableEq d]
theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl
end HeisenbergPort

namespace DaviesPort.SpinSymmetry
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
variable {n : ℕ}

private theorem permU_one : permU (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp [permU, Matrix.one_apply, funext_iff]

theorem permU_mul_left (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X) x y = X (x ∘ π) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [permU, h]
  · simp

theorem permU_mul (π τ : Equiv.Perm (Fin n)) : permU π * permU τ = permU (π * τ) := by
  ext x y
  rw [permU_mul_left]
  simp only [permU, Matrix.of_apply, Function.comp_apply]
  congr 1
  apply propext
  constructor
  · exact fun h k ↦ by simpa using h (π.symm k)
  · exact fun h k ↦ by simpa using h (π k)

theorem permU_adjoint (π : Equiv.Perm (Fin n)) : (permU π)ᴴ = permU π⁻¹ := by
  ext x y
  simp only [permU, Matrix.conjTranspose_apply, Matrix.of_apply, inv_inv]
  have q : (∀ k, y k = x (π⁻¹ k)) ↔ (∀ k, x k = y (π k)) := by
    constructor
    · exact fun h k ↦ by simpa using (h (π k)).symm
    · exact fun h k ↦ by simpa using (h (π⁻¹ k)).symm
  by_cases h : ∀ k, y k = x (π⁻¹ k)
  · rw [if_pos h, if_pos (q.mp h)]
    simp
  · rw [if_neg h, if_neg (mt q.mpr h)]
    simp

theorem permU_unitary (π : Equiv.Perm (Fin n)) :
    permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change permU π * (permU π)ᴴ = 1
  rw [permU_adjoint, permU_mul, mul_inv_cancel, permU_one]

theorem tensorPow_one : tensorPow n (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem permU_mul_right (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (X * permU π) x y = X x (y ∘ π.symm) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp

theorem permU_local (π : Equiv.Perm (Fin n)) (i : Fin n) (a : Fin 3) :
    permU π * pauliAt i a = pauliAt (π i) a * permU π := by
  ext x y
  rw [permU_mul_left, permU_mul_right]
  simp only [pauliAt, Matrix.of_apply, Function.comp_apply, π.symm_apply_apply]
  have h : (∀ k ≠ i, x (π k) = y k) ↔ ∀ k ≠ π i, x k = y (π.symm k) := by
    constructor
    · intro hx k hk
      have hi : π.symm k ≠ i := fun he ↦ hk (by rw [← he, π.apply_symm_apply])
      simpa using hx (π.symm k) hi
    · intro hx k hk
      simpa using hx (π k) (π.injective.ne hk)
  by_cases hleft : ∀ k ≠ i, x (π k) = y k
  · rw [if_pos hleft, if_pos (h.mp hleft)]
  · rw [if_neg hleft, if_neg (mt h.mpr hleft)]

theorem permU_commutes_Stot (π : Equiv.Perm (Fin n)) (a : Fin 3) :
    Commute (permU π) (Stot n a) := by
  change _ * _ = _ * _
  simp only [Stot, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, permU_local]
  exact congrArg _ (Equiv.sum_comp π (fun i ↦ pauliAt i a * permU π))

theorem Lloc_preserves_commSn (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hn : 1 ≤ n) {X : Op n} (hX : X ∈ commSn n) :
    Lloc β n X ∈ commSn n := by
  rw [commSn, Submodule.mem_iInf] at hX ⊢
  intro π
  let P := permU π
  have hU := permU_unitary π
  have h₁ : Pᴴ * P = 1 := hU.1
  have h₂ : P * Pᴴ = 1 := hU.2
  have hc := hX π
  change P * X - X * P = 0 at hc
  have fixed : P * X * Pᴴ = X := by rw [sub_eq_zero.mp hc, mul_assoc, h₂, mul_one]
  have h := DaviesMFHeis.theorem_3_1 β hβ n hn (1 : Matrix.specialUnitaryGroup Bool ℂ) π X
  change Lloc β n ((tensorPow n 1 * P) * X * (tensorPow n 1 * P)ᴴ) =
    (tensorPow n 1 * P) * Lloc β n X * (tensorPow n 1 * P)ᴴ at h
  rw [tensorPow_one, one_mul, fixed] at h
  change P * Lloc β n X - Lloc β n X * P = 0
  apply sub_eq_zero.mpr
  simpa only [mul_assoc, h₁, mul_one] using congrArg (fun Z ↦ Z * P) h.symm

end DaviesPort.SpinSymmetry

section

/-! # Faithfulness of the mission's KMS inner product

At every finite inverse temperature the weight in the KMS inner product is
strictly positive. Its square root embeds the inner product into the
Hilbert–Schmidt inner product by sandwiching observables on both sides. -/

namespace DaviesMissionPort

open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

/-- Positive partition function of the mission's concrete Hamiltonian. -/
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1

/-- Every real power of the Gibbs density is positive definite. -/
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)

/-- Core for the KMS inner product using precisely the platform's trace formula. -/
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }

end DaviesMissionPort

end

namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis

/-- For any positive rotational rank, the sector Casimir gives the exact
coefficient `ℓ(ℓ+1)/(2n)` for the collective contribution. -/
theorem rotational_form (β : ℝ) (n ℓ : ℕ) {O : Op n} (hO : O ∈ Asec n ℓ) :
    dirichlet β (((n : ℂ)⁻¹) • Lsu2 n) O =
      (((ℓ : ℝ) * (ℓ + 1)) / (2 * (n : ℝ))) * kmsNormSq β O := by
  have hk : (-2 : ℂ) • Lsu2 n O = ((ℓ * (ℓ + 1) : ℕ) : ℂ) • O :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp hO.2)
  have hL : -(Lsu2 n O) = (((ℓ * (ℓ + 1) : ℕ) : ℂ) / 2) • O := calc
    _ = (1 / 2 : ℂ) • ((-2 : ℂ) • Lsu2 n O) := by rw [smul_smul]; norm_num
    _ = _ := by rw [hk, smul_smul]; congr 1; ring
  let r := (ℓ : ℝ) * (ℓ + 1) / (2 * n)
  have hscaled : -((((n : ℂ)⁻¹) • Lsu2 n) O) = (r : ℂ) • O := by
    rw [LinearMap.smul_apply, ← smul_neg, hL, smul_smul]
    congr 1
    dsimp [r]
    push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  simp only [dirichlet, hscaled, kmsNormSq, kmsInner, Matrix.mul_smul, trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, r]

/-- The physical sector estimate with the constant `1`, valid at every
nonnegative inverse temperature. -/
theorem rotational_dirichlet_lower {β : ℝ} (hβ : 0 ≤ β)
    {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) {O : Op n} (hO : O ∈ Asec n ℓ) :
    1 / (n : ℝ) * kmsNormSq β O ≤ dirichlet β (Lloc β n) O := by
  obtain ⟨_, _, _, h⟩ := DaviesMFHeis.proposition_3_13 β hβ n hn
  obtain ⟨hp, hle⟩ := h O
  rw [rotational_form β n ℓ hO] at hp hle
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ' : 1 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hc : 0 < ((ℓ : ℝ) * (ℓ + 1)) / (2 * n) := by positivity
  have hv := (mul_nonneg_iff_of_pos_left hc).mp hp
  apply le_trans (mul_le_mul_of_nonneg_right _ hv) hle
  field_simp
  nlinarith [sq_nonneg ((ℓ : ℝ) - 1)]

end DaviesMissionPort

section

/-! # The local Davies generator commutes with infinitesimal collective rotations -/

namespace DaviesMissionPort.Infinitesimal
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}

private theorem deriv_mul {d : Type} [Fintype d] [DecidableEq d] (S X Y : Matrix d d ℂ) :
    adL S (X*Y) = adL S X * Y + X * adL S Y := by
  change S * (X * Y) - (X * Y) * S = (S * X - X * S) * Y + X * (S * Y - Y * S)
  noncomm_ring

private theorem deriv_star {d : Type} [Fintype d] [DecidableEq d] {S : Matrix d d ℂ}
    (hS : S.IsHermitian) (X : Matrix d d ℂ) : adL S Xᴴ = -(adL S X)ᴴ := by
  change S * Xᴴ - Xᴴ * S = -(S * X - X * S)ᴴ
  simp only [conjTranspose_sub,conjTranspose_mul,hS.eq,neg_sub]

private theorem triple {d : Type} [Fintype d] [DecidableEq d] {S : Matrix d d ℂ}
    (hS : S.IsHermitian) (A B C X : Matrix d d ℂ)
    (hA : adL S A = 0) (hB : adL S B = Complex.I • C) (hC : adL S C = (-Complex.I) • B) :
    adL S (Aᴴ*X*A + Bᴴ*X*B + Cᴴ*X*C) =
      Aᴴ*adL S X*A + Bᴴ*adL S X*B + Cᴴ*adL S X*C := by
  have ha : adL S Aᴴ = 0 := by rw [deriv_star hS,hA]; simp
  have hb : adL S Bᴴ = Complex.I • Cᴴ := by rw [deriv_star hS,hB,conjTranspose_smul]; simp
  have hc : adL S Cᴴ = (-Complex.I) • Bᴴ := by rw [deriv_star hS,hC,conjTranspose_smul]; simp
  simp only [map_add, deriv_mul, ha,hb,hc,hA,hB,hC, zero_mul,mul_zero,zero_add,add_zero,
    Matrix.smul_mul, Matrix.mul_smul, add_mul, neg_smul, neg_mul, mul_neg]
  abel

private theorem local_axis (i : Fin n) (a b c : Fin 3) (z : ℂ)
    (h : pauli a * pauli b - pauli b * pauli a = (2 * z) • pauli c) :
    adL (Stot n a) (spinAt i b) = z • spinAt i c := by
  have hsame : pauliAt i a * pauliAt i b - pauliAt i b * pauliAt i a =
      (2 * z) • pauliAt i c := by
    change siteOp i _ * siteOp i _ - siteOp i _ * siteOp i _ = _
    rw [DaviesPort.siteOp_mul, DaviesPort.siteOp_mul]
    ext x y
    have hxy := congrFun (congrFun h (x i)) (y i)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
    simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp_all
  have hsum : ∑ j, (pauliAt j a * pauliAt i b - pauliAt i b * pauliAt j a) =
      (2 * z) • pauliAt i c := by
    rw [Finset.sum_eq_single i]
    · exact hsame
    · intro j _ hji
      exact sub_eq_zero.mpr (DaviesPort.siteOp_commute hji _ _).eq
    · simp
  change Stot n a * spinAt i b - spinAt i b * Stot n a = _
  simp only [spinAt_eq_half, Stot, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← smul_sub, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, hsum, smul_smul]
  congr 1
  ring

private theorem filter_deriv {d : Type} [Fintype d] [DecidableEq d] {H S : Matrix d d ℂ}
    (hH : H.IsHermitian) (hc : Commute H S) (J : Matrix d d ℂ) (ω : ℝ) :
    adL S (bohrComp hH J ω) = bohrComp hH (adL S J) ω := by
  have hp (r : ℝ) : adL S (specProj hH r) = 0 := by
    change S * specProj hH r - specProj hH r * S = 0
    rw [sub_eq_zero, HeisenbergPort.specProj_cfc]
    exact (hc.cfc_real _).symm.eq
  unfold bohrComp
  simp only [map_sum]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  split_ifs <;> simp only [map_zero,deriv_mul,hp,zero_mul,mul_zero,zero_add,add_zero]

private theorem filter_smul {d : Type} [Fintype d] [DecidableEq d] {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) (z : ℂ) :
    bohrComp hH (z • J) ω = z • bohrComp hH J ω := by
  simp only [bohrComp, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  split_ifs <;> simp

private theorem gain_axis (i : Fin n) (a : Fin 3) (ω : ℝ) (X : Op n) :
    let B := fun j ↦ bohrComp (Hn_isHermitian n) (spinAt i j) ω
    adL (Stot n a) (∑ j, (B j)ᴴ * X * B j) = ∑ j, (B j)ᴴ * adL (Stot n a) X * B j := by
  intro B
  let b := a+1
  let c := a+2
  have hrot (q r : Fin 3) (z : ℂ) (h : pauli a * pauli q - pauli q * pauli a = (2*z) • pauli r) :
      adL (Stot n a) (B q) = z • B r := by
    have hh : Commute (Hn n) (Stot n a) := (DaviesPort.casimir_commutes n a).smul_left _
    calc
      _ = bohrComp (Hn_isHermitian n) (adL (Stot n a) (spinAt i q)) ω :=
        filter_deriv (Hn_isHermitian n) hh _ _
      _ = bohrComp (Hn_isHermitian n) (z • spinAt i r) ω := by rw [local_axis i a q r z h]
      _ = _ := filter_smul (Hn_isHermitian n) _ _ _
  have hA : adL (Stot n a) (B a) = 0 := by simpa using hrot a a 0 (by simp)
  have hB : adL (Stot n a) (B b) = Complex.I • B c := by
    apply hrot
    dsimp [b,c]
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    have h12 : (1 : Fin 3) + 2 = 0 := by decide
    have h21 : (2 : Fin 3) + 1 = 0 := by decide
    have h22 : (2 : Fin 3) + 2 = 1 := by decide
    fin_cases a <;> change (pauli _ * pauli _ - _ = (2 * _) • pauli _)
    all_goals
      simp only [zero_add,h11,h12,h21,h22,Fin.reduceFinMk]
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool,
        Complex.I_mul_I, mul_assoc] <;> ring
  have hC : adL (Stot n a) (B c) = (-Complex.I) • B b := by
    apply hrot
    dsimp [b,c]
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    have h12 : (1 : Fin 3) + 2 = 0 := by decide
    have h21 : (2 : Fin 3) + 1 = 0 := by decide
    have h22 : (2 : Fin 3) + 2 = 1 := by decide
    fin_cases a <;> change (pauli _ * pauli _ - _ = (2 * _) • pauli _)
    all_goals
      simp only [zero_add,h11,h12,h21,h22,Fin.reduceFinMk]
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool,
        Complex.I_mul_I, mul_assoc] <;> ring
  have h := triple (Stot_isHermitian n a) (B a) (B b) (B c) X hA hB hC
  have hs (Y : Op n) : ∑ j, (B j)ᴴ * Y * B j = (B a)ᴴ*Y*B a + (B b)ᴴ*Y*B b + (B c)ᴴ*Y*B c := by
    let f := fun j ↦ (B j)ᴴ * Y * B j
    change ∑ j, f j = _
    rw [← Equiv.sum_comp (Equiv.addLeft a) f, Fin.sum_univ_three]
    change f (a + 0) + f (a + 1) + f (a + 2) = f a + f b + f c
    rw [add_zero]
  simpa only [hs] using h

private theorem dissipators_eq {d J : Type} [Fintype d] [DecidableEq d] [Fintype J] (A : J → Matrix d d ℂ) (X : Matrix d d ℂ) :
    (∑ j, dissipator (A j)) X = jumpTwirl A X -
      (1 / 2 : ℂ) • (jumpTwirl A 1 * X + X * jumpTwirl A 1) := by
  simp only [LinearMap.sum_apply, dissipator, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.add_apply,
    jumpTwirl, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_one, mul_assoc]


/-- On the exact public generator all three collective commutator operators
commute with the dissipative dynamics, by rotation of each filtered jump triple. -/
theorem Lloc_adL (n : ℕ) (β : ℝ) (a : Fin 3) (X : Op n) :
    adL (Stot n a) (Lloc β n X) = Lloc β n (adL (Stot n a) X) := by
  let S := Stot n a
  let B (ω : ℝ) (k : Fin n × Fin 3) := bohrComp (Hn_isHermitian n) (spinAt k.1 k.2) ω
  have hg (ω : ℝ) (Y : Op n) : adL S (jumpTwirl (B ω) Y) = jumpTwirl (B ω) (adL S Y) := by
    simp only [jumpTwirl, Fintype.sum_prod_type, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa only [map_sum] using gain_axis i a ω Y
  have hl (ω : ℝ) : adL S (jumpTwirl (B ω) 1) = 0 := by
    rw [hg, show adL S 1 = 0 by change S * 1 - 1 * S = 0; simp]
    simp [jumpTwirl]
  have freq (ω : ℝ) : adL S ((∑ j, dissipator (B ω j)) X) = (∑ j, dissipator (B ω j)) (adL S X) := by
    rw [dissipators_eq, dissipators_eq, map_sub, map_smul, map_add, deriv_mul, deriv_mul, hg, hl]
    simp
  unfold Lloc daviesGen
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [LinearMap.smul_apply, map_smul]
  congr 1
  exact freq ω

/-- Commutation with the collective Casimir follows by summing the squares of
three commuting actions of the local generator. -/
theorem Lloc_commutes_Casimir (n : ℕ) (β : ℝ) : Commute (Lloc β n) ((-2 : ℂ) • Lsu2 n) := by
  have h (a : Fin 3) : Commute (Lloc β n) (adL (Stot n a)) := by
    ext1 X
    exact (Lloc_adL n β a X).symm
  apply Commute.smul_right
  unfold Lsu2
  apply Commute.sum_right
  intro a _
  exact ((h a).mul_right (h a)).smul_right _

end DaviesMissionPort.Infinitesimal

end

section

/- Adapted from the Apache-2.0 Formal Papers proof of adjoint spin quantization. -/

namespace DaviesMissionPort
open Matrix Sl2StarRep MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace ComplexConjugate ComplexOrder

@[simp] private theorem adL_apply {d : Type} [Fintype d] [DecidableEq d] (A X : Matrix d d ℂ) :
    adL A X = A * X - X * A := rfl
private theorem adjoint_commutator {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) :
    adL A ∘ₗ adL B - adL B ∘ₗ adL A =
      adL (A * B - B * A) := by
  ext1 X
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, adL_apply]
  noncomm_ring

private theorem adjoint_smul {d : Type} [Fintype d] [DecidableEq d] (c : ℂ) (A : Matrix d d ℂ) :
    adL (c • A) = c • adL A := by
  ext1 X
  simp only [LinearMap.smul_apply, adL_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem cartesian_starRep (X Y Z : Module.End ℂ E)
    (hx : X.IsSymmetric) (hy : Y.IsSymmetric) (hz : Z.IsSymmetric)
    (hxy : X ∘ₗ Y - Y ∘ₗ X = Complex.I • Z)
    (hyz : Y ∘ₗ Z - Z ∘ₗ Y = Complex.I • X)
    (hzx : Z ∘ₗ X - X ∘ₗ Z = Complex.I • Y) :
    IsSl2StarRep Z (X + Complex.I • Y) (X - Complex.I • Y) where
  sz_isSymmetric := hz
  sp_adjoint_sm u v := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, inner_add_left,
      inner_smul_left, inner_sub_right, inner_smul_right, Complex.conj_I, hx u v, hy u v]
    ring
  comm_sp_sm := by
    calc
      _ = (-2 * Complex.I) • (X ∘ₗ Y - Y ∘ₗ X) := by
        simp only [LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_sub,
          LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hxy, smul_smul]; simp [mul_assoc]
  comm_sz_sp := by
    calc
      _ = (Z ∘ₗ X - X ∘ₗ Z) - Complex.I • (Y ∘ₗ Z - Z ∘ₗ Y) := by
        simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hzx, hyz, smul_smul, Complex.I_mul_I]; module
  comm_sz_sm := by
    calc
      _ = (Z ∘ₗ X - X ∘ₗ Z) + Complex.I • (Y ∘ₗ Z - Z ∘ₗ Y) := by
        simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hzx, hyz, smul_smul, Complex.I_mul_I]; module

private theorem cartesian_casimir (X Y Z : Module.End ℂ E) :
    casimirOp Z (X + Complex.I • Y) (X - Complex.I • Y) = X ^ 2 + Y ^ 2 + Z ^ 2 := by
  rw [casimirOp_def]
  simp only [sq, Module.End.mul_eq_comp, LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add,
    LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
  match_scalars <;> ring_nf
  simp

private theorem even_spin_of_integral_weights [FiniteDimensional ℂ E]
    {Z P M : Module.End ℂ E} (h : IsSl2StarRep Z P M)
    (n : ℕ) (hmag : ∀ m : ℤ, ∀ v : E, v ≠ 0 → Z v = szEigenvalue m • v → Even m ∧ m ≤ 2 * (n : ℤ))
    {c : ℂ} (hc : Module.End.HasEigenvalue (casimirOp Z P M) c) :
    ∃ l ≤ n, c = (l : ℂ) * (l + 1) := by
  obtain ⟨v, hv, hv0⟩ := hc.exists_hasEigenvector
  by_contra hnone
  have horth : v ∈ (⨆ p : ℕ × ℤ, sector Z P M p.1 p.2)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    refine (Submodule.mem_iInf _).mpr fun p w hw ↦ ?_
    by_cases hw0 : w = 0
    · simp [hw0]
    have hvalid : -(p.1 : ℤ) ≤ p.2 ∧ p.2 ≤ (p.1 : ℤ) ∧ Even ((p.1 : ℤ) - p.2) := by
      by_contra hh
      rw [h.sector_eq_bot_of_not_valid hh] at hw
      exact hw0 (by simpa using hw)
    let e := h.raiseToTopIsometry p.1 p.2 hvalid.1 hvalid.2.1 hvalid.2.2
    let t := e ⟨w,hw⟩
    have ht : (t : E) ≠ 0 := by
      intro hz
      have hh : t = 0 := Subtype.ext hz
      apply hw0
      exact congrArg Subtype.val (e.injective (hh.trans e.map_zero.symm))
    obtain ⟨⟨r,hr⟩,hn⟩ := hmag p.1 t ht (mem_sector_iff.mp t.property).2
    obtain ⟨s, hs⟩ := hvalid.2.2
    have hj : p.1 = 2 * (p.1 / 2) := by omega
    have hne : casimirEigenvalue p.1 ≠ c := by
      intro he
      apply hnone
      refine ⟨p.1 / 2, by omega, ?_⟩
      rw [← he, casimirEigenvalue_def]
      conv_lhs => rw [hj]
      push_cast
      ring
    exact h.casimirOp_isSymmetric.orthogonalFamily_eigenspaces hne
      ⟨w, Module.End.mem_eigenspace_iff.mpr (mem_sector_iff.mp hw).1⟩ ⟨v, hv⟩
  rw [h.iSup_sector_eq_top, Submodule.top_orthogonal_eq_bot] at horth
  exact hv0 (by simpa using horth)


end
/-- Number of occupied down-spin entries in a computational bitstring. -/
def downCount {n : ℕ} (b : Fin n → Bool) : ℕ := (Finset.univ.filter fun i ↦ b i = true).card

private theorem spinZ_diag {n : ℕ} (i : Fin n) :
    spinAt i 2 = diagonal (fun b ↦ (1 / 2 : ℂ) - if b i = true then 1 else 0) := by
  ext b t
  by_cases h : b = t
  · subst t
    cases he : b i <;> norm_num [spinAt,siteOp,pauli,he,Matrix.smul_apply]
  · by_cases ho : ∀ j ≠ i, b j = t j
    · have hi : b i ≠ t i := by
        intro he; apply h; funext j; by_cases hj : j = i
        · simpa [hj] using he
        · exact ho j hj
      simp [spinAt,siteOp,pauli,h,hi,Matrix.smul_apply]
    · simp [spinAt,siteOp,ho,h]

/-- Explicit longitudinal magnetization in the computational basis. -/
theorem magnetization_diagonal (n : ℕ) :
    Stot n 2 = diagonal (fun b ↦ (n : ℂ) / 2 - (downCount b : ℂ)) := by
  have hs : Stot n 2 = ∑ i, spinAt i 2 := by simp [Stot,spinAt_eq_half,Finset.smul_sum]
  ext b t
  by_cases he : b = t
  · subst t
    simp only [hs, Matrix.sum_apply, spinZ_diag, diagonal_apply_eq, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole, downCount]
    ring
  · simp [hs, Matrix.sum_apply, spinZ_diag, diagonal_apply_ne _ he]

theorem adjoint_z_integral (n : ℕ) (m : ℤ) (v : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hv : v ≠ 0) (hz : adL (Stot n 2) v = szEigenvalue m • v) : Even m ∧ m ≤ 2 * (n : ℤ) := by
  classical
  obtain ⟨b, t, hbt⟩ : ∃ b t, v b t ≠ 0 := by
    by_contra! h
    exact hv (Matrix.ext h)
  have hh := congrFun (congrFun hz b) t
  simp only [adL_apply, magnetization_diagonal, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, szEigenvalue_def] at hh
  have hdiff : ((downCount t : ℂ) - (downCount b : ℂ)) = (m : ℂ) / 2 := by
    apply mul_right_cancel₀ hbt
    linear_combination hh
  have he : ((downCount t : ℂ) - (downCount b : ℂ)) * 2 = m := (eq_div_iff (by norm_num)).mp hdiff
  have hint : ((downCount t : ℤ) - (downCount b : ℤ)) * 2 = m := by exact_mod_cast he
  have hb : downCount t ≤ n := by simpa [downCount] using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ t i = true))
  exact ⟨⟨(downCount t : ℤ) - downCount b, by omega⟩, by omega⟩

namespace ObservableHilbert

/-- Hilbert–Schmidt norm for the observable representation. -/
noncomputable scoped instance instObservableNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixNormedAddCommGroup (1 : Op n) Matrix.PosDef.one

/-- Hilbert–Schmidt inner product for the observable representation. -/
noncomputable scoped instance instObservableInnerProductSpace (n : ℕ) :
    InnerProductSpace ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixInnerProductSpace (1 : Op n) Matrix.PosSemidef.one

end ObservableHilbert

open scoped ObservableHilbert

/-- The Cartesian infinitesimal rotations acting on all observables. -/
noncomputable abbrev adjointAxis (n : ℕ) (a : Fin 3) := adL (Stot n a)

/-- The Hermitian ladder representation of collective conjugation on the matrix algebra. -/
theorem observableSl2StarRep (n : ℕ) :
    IsSl2StarRep (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) := by
  let J := fun a ↦ adL (Stot n a)
  have sym (a) : (J a).IsSymmetric := by
    intro A B
    change (B * 1 * (adL (Stot n a) A)ᴴ).trace =
      (adL (Stot n a) B * 1 * Aᴴ).trace
    simp only [adL_apply, mul_one, conjTranspose_sub, conjTranspose_mul,
      (Stot_isHermitian n a).eq, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
    rw [← Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  obtain ⟨hxy, hyz, hzx⟩ := DaviesPort.Stot_commutators n
  exact cartesian_starRep (J 0) (J 1) (J 2) (sym 0) (sym 1) (sym 2)
    (by dsimp only [J]; rw [adjoint_commutator, hxy, adjoint_smul])
    (by dsimp only [J]; rw [adjoint_commutator, hyz, adjoint_smul])
    (by dsimp only [J]; rw [adjoint_commutator, hzx, adjoint_smul])
/-- Cartesian and ladder-operator expressions of the physical adjoint Casimir agree. -/
theorem physical_adjoint_casimir (n : ℕ) :
    casimirOp (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) = (-2 : ℂ) • Lsu2 n := by
  rw [cartesian_casimir, Lsu2, Finset.smul_sum, Fin.sum_univ_three]
  simp only [smul_smul, show (-2 : ℂ) * (-(1 / 2)) = 1 by norm_num, one_smul,
    pow_two, Module.End.mul_eq_comp,adjointAxis]

/-- Every eigenvalue of the adjoint Casimir on all `n`-qubit observables is
`ℓ(ℓ+1)` for an integer `0 ≤ ℓ ≤ n`. -/
theorem physical_rank_bounds (n : ℕ) {k : ℂ} (hk : ((-2 : ℂ) • Lsu2 n).HasEigenvalue k) :
    ∃ ℓ ≤ n, k = ((ℓ * (ℓ + 1) : ℕ) : ℂ) := by
  rw [← physical_adjoint_casimir] at hk
  obtain ⟨ℓ,hℓ,he⟩ := even_spin_of_integral_weights (observableSl2StarRep n) n (adjoint_z_integral n) hk
  exact ⟨ℓ,hℓ,by simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using he⟩

end DaviesMissionPort

end

section

/-! # The gap of commuting finite-dimensional sectors

Each nonzero eigenspace of the first map contains an eigenvector for the second
when restricted to a common invariant subspace. The statement includes empty
sectors and uses the platform's extended-real convention for their infima.
-/

namespace DaviesMissionPort
open DaviesMFHeis

private theorem sector_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (L C : Module.End ℂ V) (hLC : Commute L C)
    (W : Submodule ℂ V) (hW : ∀ x ∈ W, C x ∈ W) {μ : ℂ} (hμ : μ ∈ eigsOn L W) :
    ∃ k : ℂ, C.HasEigenvalue k ∧ μ ∈ eigsOn L (W ⊓ Module.End.eigenspace C k) := by
  obtain ⟨x,hx,hx0,hxL⟩ := hμ
  let U := W ⊓ Module.End.eigenspace L μ
  have hxU : x ∈ U := ⟨hx, Module.End.mem_eigenspace_iff.mpr hxL⟩
  have hCU : ∀ ⦃y⦄, y ∈ U → C y ∈ U := by
    intro y hy
    refine ⟨hW y hy.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [show L (C y) = C (L y) from congrArg (fun F : Module.End ℂ V ↦ F y) hLC.eq,
      Module.End.mem_eigenspace_iff.mp hy.2, map_smul]
  let : Nontrivial U := ⟨⟨⟨x,hxU⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨k,hk⟩ := Module.End.exists_eigenvalue (C.restrict hCU)
  obtain ⟨y,hy,hy0⟩ := hk.exists_hasEigenvector
  have hC : C (y : V) = k • (y : V) := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy)
  have hker := Module.End.mem_eigenspace_iff.mpr hC
  have hy' : (y : V) ≠ 0 := fun h ↦ hy0 (Subtype.ext h)
  exact ⟨k, Module.End.hasEigenvalue_of_hasEigenvector ⟨hker,hy'⟩, y,
    ⟨y.property.1,hker⟩, hy', Module.End.mem_eigenspace_iff.mp y.property.2⟩

/-- When only rank zero can contain a stationary vector, the nonzero gap on
`W` is the minimum of its rank-zero gap and the raw spectral infima on ranks
`1,…,n`. Rank labels need not occur. -/
theorem sector_gap_eq_min {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (L C : Module.End ℂ V) (hLC : Commute L C) (W : Submodule ℂ V)
    (hW : ∀ x ∈ W, C x ∈ W) (n : ℕ) (κ : ℕ → ℂ)
    (hspec : ∀ k : ℂ, C.HasEigenvalue k → ∃ ℓ ≤ n, k = κ ℓ)
    (hzero : ∀ ℓ ∈ Finset.Icc 1 n, 0 ∉ eigsOn L (W ⊓ Module.End.eigenspace C (κ ℓ))) :
    gapOn L W = min (gapOn L (W ⊓ Module.End.eigenspace C (κ 0)))
      (⨅ ℓ ∈ Finset.Icc 1 n, minSpecOn L (W ⊓ Module.End.eigenspace C (κ ℓ))) := by
  let S := fun ℓ ↦ W ⊓ Module.End.eigenspace C (κ ℓ)
  have hi (ℓ : ℕ) {μ : ℂ} (h : μ ∈ eigsOn L (S ℓ)) : μ ∈ eigsOn L W := by
    obtain ⟨x,hx,h0,he⟩ := h
    exact ⟨x,hx.1,h0,he⟩
  apply le_antisymm
  · apply le_min
    · apply le_sInf
      rintro _ ⟨μ, ⟨h,h0⟩, rfl⟩
      exact sInf_le ⟨μ, ⟨hi 0 h,h0⟩,rfl⟩
    · refine le_iInf fun ℓ ↦ le_iInf fun hℓ ↦ ?_
      apply le_sInf
      rintro _ ⟨μ,h,rfl⟩
      have h0 : μ ≠ 0 := fun hz ↦ hzero ℓ hℓ (hz ▸ h)
      exact sInf_le ⟨μ, ⟨hi ℓ h,h0⟩,rfl⟩
  · apply le_sInf
    rintro _ ⟨μ,⟨hμ,h0⟩,rfl⟩
    obtain ⟨k,hk,h⟩ := sector_eigenvector L C hLC W hW hμ
    obtain ⟨ℓ,hℓ,rfl⟩ := hspec k hk
    rcases Nat.eq_zero_or_pos ℓ with rfl | hp
    · exact (min_le_left _ _).trans (sInf_le ⟨μ,⟨h,h0⟩,rfl⟩)
    · have hmem : ℓ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hp,hℓ⟩
      exact (min_le_right _ _).trans (iInf_le_of_le ℓ (iInf_le_of_le hmem (sInf_le ⟨μ,h,rfl⟩)))

end DaviesMissionPort

end

namespace DaviesMissionPort
open Matrix DaviesMFHeis MFHeisGibbs

private theorem physical_Asec_eq (n ℓ : ℕ) : Asec n ℓ = commSn n ⊓
    Module.End.eigenspace ((-2 : ℂ) • Lsu2 n) (((ℓ * (ℓ+1) : ℕ) : ℂ)) := by
  rw [Asec, Module.End.eigenspace_def]
  rfl

private theorem commSn_iff {n : ℕ} (X : Op n) : X ∈ commSn n ↔
    ∀ π : Equiv.Perm (Fin n), Commute (permU π) X := by
  simp only [commSn, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ π, permU π * X - X * permU π = 0) ↔ _
  simp only [sub_eq_zero, commute_iff_eq]

private theorem Casimir_preserves_commSn (n : ℕ) (Y : Op n) (hY : Y ∈ commSn n) :
    ((-2 : ℂ) • Lsu2 n) Y ∈ commSn n := by
  have hstep (a : Fin 3) (X : Op n) (hX : X ∈ commSn n) : adL (Stot n a) X ∈ commSn n := by
    apply (commSn_iff _).mpr
    intro π
    have hs := DaviesPort.SpinSymmetry.permU_commutes_Stot π a
    have hx := (commSn_iff _).mp hX π
    exact (hs.mul_right hx).sub_right (hx.mul_right hs)
  simp only [LinearMap.smul_apply, Lsu2, LinearMap.sum_apply, LinearMap.comp_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro a _
  exact (commSn n).smul_mem _ (hstep a _ (hstep a Y hY))

private theorem positive_sector_no_stationary {β : ℝ} (hβ : 0 ≤ β) {n ℓ : ℕ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) : 0 ∉ eigsOn (Lloc β n) (Asec n ℓ) := by
  rintro ⟨X,hX,hXne,hL⟩
  have hL' : Lloc β n X = 0 := by simpa using hL
  have hbound := rotational_dirichlet_lower hβ hn hℓ hX
  have hz : dirichlet β (Lloc β n) X = 0 := by simp [dirichlet,hL',kmsInner]
  rw [hz] at hbound
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (Op n))
  have hp : 0 < kmsNormSq β X := (re_inner_self_pos (𝕜 := ℂ)).mpr hXne
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact (not_lt_of_ge hbound) (mul_pos (by positivity) hp)

/-- Observation 3.4: invariant physical tensor ranks and the exact minimum
formula, including empty sectors in the extended-real infimum. -/
theorem observation_3_4 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) :
    (∀ ℓ : ℕ, ∀ X ∈ Asec n ℓ, Lloc β n X ∈ Asec n ℓ) ∧
    gapOn (Lloc β n) (commSn n) = min (gapOn (Lloc β n) (Asec n 0))
      (⨅ ℓ ∈ Finset.Icc 1 n, minSpecOn (Lloc β n) (Asec n ℓ)) := by
  let C := (-2 : ℂ) • Lsu2 n
  have hc := Infinitesimal.Lloc_commutes_Casimir n β
  constructor
  · intro ℓ X hX
    rw [physical_Asec_eq] at hX ⊢
    refine ⟨DaviesPort.SpinSymmetry.Lloc_preserves_commSn n β hβ hn hX.1,
      Module.End.mem_eigenspace_iff.mpr ?_⟩
    have he := Module.End.mem_eigenspace_iff.mp hX.2
    rw [show ((-2 : ℂ) • Lsu2 n) (Lloc β n X) = Lloc β n (((-2 : ℂ) • Lsu2 n) X) from
      congrArg (fun T : Module.End ℂ (Op n) ↦ T X) hc.symm.eq, he, map_smul]
  · simp only [physical_Asec_eq]
    apply sector_gap_eq_min _ _ hc _ (Casimir_preserves_commSn n) n _ (fun _ ↦ physical_rank_bounds n)
    intro ℓ hℓ
    rw [← physical_Asec_eq]
    exact positive_sector_no_stationary hβ hn (Finset.mem_Icc.mp hℓ).1

end DaviesMissionPort

open Matrix MFHeisGibbs DaviesMFHeis

theorem solution (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) :
    (∀ ℓ : ℕ, ∀ X ∈ Asec n ℓ, Lloc β n X ∈ Asec n ℓ) ∧
    gapOn (Lloc β n) (commSn n) = min (gapOn (Lloc β n) (Asec n 0))
      (⨅ ℓ ∈ Finset.Icc 1 n, minSpecOn (Lloc β n) (Asec n ℓ)) := DaviesMissionPort.observation_3_4 β hβ n hn
