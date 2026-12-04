-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.intRel_whit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:04:28.854356+00:00
-- url     : https://prove2.me/submissions/6fd1ba5b-dcc3-4b13-9efe-c985302d3ae4

import Definitions.hex_f5.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ContinuousInfGL
import Definitions.hex_6f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_AvgIntegralSwap
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_4e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousUnipotentColumnWhittakerTransform
import Definitions.hex_a8.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_HasDerivAtOfIntRel
import Theorems.hex_9d.hex_4a.Thm_PositivityTheory_Rg_Cz_intRel_colT
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_18.hex_fa.Thm_GlobalTheory_CuspRep_Generic_good_colT
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric GlobalTheory.CuspRep.Generic
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.Rg.Cz
theorem _root_.solution {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) (M : Matrix (Fin a) (Fin a) (Cinf E)) (hM : M * M = 0)
    (m : ℕ) : (m < a ∨ m = 0) → ∀ {f f' : GA E a → ℂ}, Good ψ m f → Good ψ m f' → IntRel M hM f f' →
      IntRel M hM (whit ψ m f) (whit ψ m f') := by
  induction m with
  | zero => exact fun _ _ _ _ _ h => h
  | succ m ih =>
    intro hm f f' hf hf' h
    have h1 : m + 1 < a := by omega
    exact ih (Or.inl (by omega)) (good_colT hψ h1 hf) (good_colT hψ h1 hf') (intRel_colT hψ M hM hf hf' h)
end PositivityTheory.Rg.Cz
