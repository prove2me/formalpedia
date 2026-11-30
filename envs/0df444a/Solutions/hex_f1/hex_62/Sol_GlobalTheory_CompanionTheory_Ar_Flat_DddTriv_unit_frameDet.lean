-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.unit_frameDet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:23.771007+00:00
-- url     : https://prove2.me/submissions/b05ffe24-d1a6-405c-8bf9-a5a0358d1df9

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_IntM_exists_lift
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_isUnit_of_quot
import Theorems.hex_43.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_isUnit_sub_iff
import Theorems.hex_08.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_frameDet_map
import Theorems.hex_3f.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_quot_of_cong
import Theorems.hex_7f.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_splitExact_of_rank
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {Ω : Type} [Field Ω]
variable {p q : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
theorem _root_.solution {R : Subring Ω} [IsLocalRing R] {ϖ : Ω} (hϖ : ϖ ∈ R) (hn : ¬ UnitIn R ϖ)
    {J : Matrix (Fin (p + q)) (Fin p) Ω} {S : Matrix (Fin q) (Fin (p + q)) Ω}
    {T : Matrix (Fin (p + q)) (Fin q) Ω} {P : Matrix (Fin p) (Fin (p + q)) Ω}
    (hJ : IntM R J) (hS : IntM R S) (hT : IntM R T) (hP : IntM R P)
    (h0 : CongM R ϖ (S * J) 0) (h1 : CongM R ϖ (P * J) 1) (h2 : CongM R ϖ (S * T) 1) :
    UnitIn R (frameDet J T) := by
  obtain ⟨J, rfl⟩ := hJ.exists_lift
  obtain ⟨S, rfl⟩ := hS.exists_lift
  obtain ⟨T, rfl⟩ := hT.exists_lift
  obtain ⟨P, rfl⟩ := hP.exists_lift
  have e0 := quot_of_cong hϖ (M := S * J) (N := 0) Matrix.map_mul (Matrix.map_zero _ (map_zero _)) h0
  have e1 := quot_of_cong hϖ (M := P * J) (N := 1) Matrix.map_mul (Matrix.map_one _ (map_zero _) (map_one _)) h1
  have e2 := quot_of_cong hϖ (M := S * T) (N := 1) Matrix.map_mul (Matrix.map_one _ (map_zero _) (map_one _)) h2
  set φ := Ideal.Quotient.mk (Ideal.span {(⟨ϖ, hϖ⟩ : R)}) with hφ
  rw [Matrix.map_zero _ (map_zero _)] at e0
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at e1 e2
  let e := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q))
  have key : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m (Fin (p + q)) R) (N : Matrix (Fin (p + q)) n R),
      (M.submatrix id e).map φ * (N.submatrix e id).map φ = (M * N).map φ := by
    intro m n _ _ _ M N
    rw [← Matrix.map_mul, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hu := (splitExact_of_rank _ p q ((J.submatrix e id).map φ) ((S.submatrix id e).map φ)
    (by rw [key, e0]) ⟨(P.submatrix id e).map φ, by rw [key, e1]⟩
    ⟨(T.submatrix e id).map φ, by rw [key, e2]⟩).1 ((T.submatrix e id).map φ) (by rw [key, e2])
  have e3 : fromCols ((J.submatrix e id).map φ) ((T.submatrix e id).map φ) =
      (fromCols (J.submatrix e id) (T.submatrix e id)).map φ := by
    ext i (j | j) <;> simp
  rw [e3, show ∀ M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R, (M.map φ).det = φ M.det from
    fun M => (RingHom.map_det φ M).symm] at hu
  have hπ : ¬ IsUnit (⟨ϖ, hϖ⟩ : R) := fun h => hn ((isUnit_sub_iff hϖ).1 h)
  have hd := isUnit_of_quot hπ hu
  rw [frameDet_map]
  exact (isUnit_sub_iff (Subtype.coe_prop _)).1 hd
end GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
