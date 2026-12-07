-- Prove2me | solution 2 for GlobalTheory.TwistChoice.famExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:21.895381+00:00
-- url     : https://prove2.me/submissions/77e90171-ded5-42e8-8701-943c34fcdf4f

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_32.hex_eb.Thm_GlobalTheory_TwistChoice_existsData
import Theorems.hex_6a.hex_2b.Thm_GlobalTheory_TwistChoice_buildsChoice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
namespace GlobalTheory.TwistChoice
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (h : FamInputs Fm) : FamExists Fm := by
  obtain ⟨x0, h⟩ := h
  refine ⟨x0, fun x hx0 hx i => ⟨fun N0 hN => ?_, buildsChoice (Fm.ties x i).baseField_isGalois⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := h x hx0 hx i
  exact existsData _ N0 (h1 N0 hN) h2 h3 h4 (Fm.ties x i).tw_cover (Fm.ties x i).baseField_isGalois
end GlobalTheory.TwistChoice
