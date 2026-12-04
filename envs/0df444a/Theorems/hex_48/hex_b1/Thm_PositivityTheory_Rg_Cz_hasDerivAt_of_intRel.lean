-- Prove2me | Theorems.hex_48.hex_b1.Thm_PositivityTheory_Rg_Cz_hasDerivAt_of_intRel
-- name    : PositivityTheory.Rg.Cz.hasDerivAt_of_intRel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:31:18.582883+00:00
-- url     : https://prove2.me/theorems/48b1896c-f3b3-5afe-8d42-c2789f060f30
-- title:
--   Cz: has Deriv At of int Rel
-- statement:
--   The Cz construction uses the has Deriv At of int Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ArchimedeanWhittakerDerivatives/HasDerivAtOfIntRel.lean#L86-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ArchimedeanWhittakerDerivatives/HasDerivAtOfIntRel.lean#L86-L97

import Definitions.hex_f5.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ContinuousInfGL
import Definitions.hex_6f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_AvgIntegralSwap
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_4e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousUnipotentColumnWhittakerTransform
import Definitions.hex_a8.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_HasDerivAtOfIntRel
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

theorem PositivityTheory.Rg.Cz.hasDerivAt_of_intRel (M : Matrix (Fin a) (Fin a) (Cinf E)) (hM : M * M = 0) {F F' : GA E a → ℂ}
    (hc : Continuous F') (h : IntRel M hM F F') (g : GA E a) :
    HasDerivAt (fun t => F (g * infGL E a (cu M hM t))) (F' g) 0 := by sorry
