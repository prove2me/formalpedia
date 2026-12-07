-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParCocompact.hR_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:42:10.761108+00:00
-- url     : https://prove2.me/submissions/af10d0bd-76b7-4967-8db9-7c41921c1a46

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_86.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMinimalIdeleHermitianBound
import Theorems.hex_3c.hex_12.Thm_GlobalTheory_CompanionTheory_ParCocompact_hform_mulVec
import Theorems.hex_00.hex_78.Thm_GlobalTheory_CompanionTheory_ParCocompact_hform_smul
import Theorems.hex_2e.hex_67.Thm_GlobalTheory_CompanionTheory_ParCocompact_hform_ratV
import Theorems.hex_b6.hex_cb.Thm_Formalism_L2_DIV_hform_smul
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_1d.hex_e1.Thm_GlobalTheory_ClassParam_hform_mulVec
import Theorems.hex_38.hex_87.Thm_GlobalTheory_Mem_ClassFinite_hform_mulVec
import Theorems.hex_81.hex_01.Thm_GlobalTheory_Member_RatElt_hform_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.CompanionTheory.ParCocompact
theorem _root_.solution (hH : Matrix (Fin n) (Fin n) E) (P : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) (c : AF F ⊗[F] E)
    (h : cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) P * JR (F := F) (AF F) hH * P = c • JR (F := F) (AF F) hH) (ξ : Fin n → E) :
    hR (AF F) σ hH (P *ᵥ ratV F ξ) (P *ᵥ ratV F ξ) = c * inclR (F := F) (AF F) (hE σ hH ξ ξ) := by
  change Formalism.UG.hform _ _ _ _ = _
  rw [hform_mulVec, h, hform_smul, hform_ratV]
end GlobalTheory.CompanionTheory.ParCocompact
