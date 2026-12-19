-- Prove2me | Theorems.hex_25.hex_4b.Thm_UpperTheory_isSplitAt_of_unramified_of_inertiaDeg_eq_one
-- name    : UpperTheory.isSplitAt_of_unramified_of_inertiaDeg_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T13:20:53.899693+00:00
-- url     : https://prove2.me/theorems/254ba0d6-e820-5944-90f8-7388c88f4b62
-- title:
--   Upper Theory: is Split At of unramified of inertia Deg eq one
-- statement:
--   The Upper Theory construction uses the is Split At of unramified of inertia Deg eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsSplitAtOfUnramifiedOfInertiaDegEqOne.lean#L6-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsSplitAtOfUnramifiedOfInertiaDegEqOne.lean#L6-L48

import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_f8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehShapeIffOfDiscreteSpectrum
import Definitions.hex_0e.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsSplitAtOfUnramifiedOfInertiaDegEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC

theorem UpperTheory.isSplitAt_of_unramified_of_inertiaDeg_eq_one :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : HeightOneSpectrum (𝓞 E)), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal → w.asIdeal.inertiaDeg ℤ = 1 → IsSplitAt w := by sorry
