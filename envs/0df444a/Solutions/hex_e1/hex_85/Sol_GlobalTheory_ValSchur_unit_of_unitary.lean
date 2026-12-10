-- Prove2me | solution 1 for GlobalTheory.ValSchur.unit_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T09:48:24.462269+00:00
-- url     : https://prove2.me/submissions/756e998e-11f1-4c99-8c3e-2d45157a2582

import Mathlib
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_8a.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValCPf
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_80.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RieszEigenvectorSesquilinearFunctionSpace
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_59.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitOfUnitary
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.Forms Matrix MeasureTheory MvPolynomial
open Formalism.REAL (fockF)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ValSchur
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {G : ι → Matrix (Fin n) (Fin n) ℂ}
omit [Fintype ι]
namespace GlobalTheory.ValSchur
theorem _root_.solution (hG : ∀ τ, (G τ).PosDef) {g : ι → Matrix (Fin n) (Fin n) ℂ} (hu : ∀ τ, (g τ)ᴴ * G τ * g τ = G τ) (τ : ι) :
    IsUnit (g τ).det := by
  have h := congrArg Matrix.det (hu τ)
  rw [det_mul] at h
  have h2 : IsUnit (G τ).det := (Matrix.isUnit_iff_isUnit_det _).1 (hG τ).isUnit
  rw [← h] at h2
  exact isUnit_of_mul_isUnit_right h2
end GlobalTheory.ValSchur
