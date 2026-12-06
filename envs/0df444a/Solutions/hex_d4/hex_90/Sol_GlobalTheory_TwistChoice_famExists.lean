-- Prove2me | solution 1 for GlobalTheory.TwistChoice.famExists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:40:31.902626+00:00
-- url     : https://prove2.me/submissions/530a16cf-844e-407a-9658-7a7f80973219

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_43.hex_33.Thm_GlobalTheory_TwistChoice_Records_good
import Theorems.hex_32.hex_eb.Thm_GlobalTheory_TwistChoice_existsData
import Theorems.hex_06.hex_98.Thm_GlobalTheory_TwistChoice_exists_choice
import Theorems.hex_10.hex_df.Thm_GlobalTheory_TwistChoice_exists_isCharOf
import Theorems.hex_c2.hex_08.Thm_GlobalTheory_TwistChoice_exists_tied_choice
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable {D : D7}
theorem buildsChoice (hG : IsGalois ℚ ↥D.LL0) : BuildsChoice D := fun _ _ _ h =>
  ⟨exists_isCharOf hG h, fun hc hr =>
    ⟨let ⟨C, hC⟩ := exists_choice hc h hr; ⟨C, hC, hC.good h⟩, fun _ hψ hl =>
      let ⟨C, h1, hC⟩ := exists_tied_choice hc h hr hψ hl; ⟨C, h1, hC, hC.good h⟩⟩⟩
end GlobalTheory.TwistChoice
end
end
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
theorem solution {eps : ℝ} {Fm : FamP eps} (h : FamInputs Fm) : FamExists Fm := by
  obtain ⟨x0, h⟩ := h
  refine ⟨x0, fun x hx0 hx i => ⟨fun N0 hN => ?_, buildsChoice (Fm.ties x i).baseField_isGalois⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := h x hx0 hx i
  exact existsData _ N0 (h1 N0 hN) h2 h3 h4 (Fm.ties x i).tw_cover (Fm.ties x i).baseField_isGalois
