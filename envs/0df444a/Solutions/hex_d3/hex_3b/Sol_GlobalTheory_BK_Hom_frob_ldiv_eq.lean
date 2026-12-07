-- Prove2me | solution 1 for GlobalTheory.BK.Hom.frob_ldiv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:26:29.942684+00:00
-- url     : https://prove2.me/submissions/db43fcc8-16d7-4992-bbc5-d3528d584808

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddOfMemLdivSet
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobMemLeftDivisorSetPhiModuleHom
import Theorems.hex_76.hex_1f.Thm_GlobalTheory_BK_Hom_map_frob_smul_one
import Theorems.hex_38.hex_04.Thm_GlobalTheory_BK_Hom_mxInv_mul_mat
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Hom
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fact l.Prime]
  {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ}
namespace GlobalTheory.BK.Hom
theorem _root_.solution (F : Hom P Q) (τ : ZMod a) {h : K⟦X⟧} {Y : Matrix ι κ K⟦X⟧}
    (hY : Y * F.mat (τ - 1) = h • (1 : Matrix ι ι K⟦X⟧)) :
    P.mx τ * Y.map (frob K l) * Q.mxInv τ * F.mat τ = frob K l h • (1 : Matrix ι ι K⟦X⟧) := by
  have hφ : Y.map (frob K l) * (F.mat (τ - 1)).map (frob K l) = frob K l h • (1 : Matrix ι ι K⟦X⟧) := by
    rw [← map_frob_smul_one l h, ← hY]
    exact (Matrix.map_mul (f := ((frob K l : K⟦X⟧ →ₐ[K] K⟦X⟧) : K⟦X⟧ →+* K⟦X⟧))).symm
  rw [Matrix.mul_assoc, mxInv_mul_mat, ← Matrix.mul_assoc,
    Matrix.mul_assoc (P.mx τ) (Y.map (frob K l)), hφ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, P.mx_mul_mxInv]
end GlobalTheory.BK.Hom
