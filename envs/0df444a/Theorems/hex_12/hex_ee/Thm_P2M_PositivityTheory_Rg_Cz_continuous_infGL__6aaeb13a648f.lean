-- Prove2me | Theorems.hex_12.hex_ee.Thm_P2M_PositivityTheory_Rg_Cz_continuous_infGL__6aaeb13a648f
-- name    : P2M_PositivityTheory_Rg_Cz_continuous_infGL__6aaeb13a648f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:25:38.646753+00:00
-- url     : https://prove2.me/theorems/12ee43e8-95af-540f-9641-01e1230029ea
-- title:
--   P2 M Positivity Theory Rg Cz continuous inf GL  6aaeb13a648f: P2 M Positivity Theory Rg Cz continuous inf GL  6aaeb13a648f
-- statement:
--   The P2 M Positivity Theory Rg Cz continuous inf GL  6aaeb13a648f construction uses the P2 M Positivity Theory Rg Cz continuous inf GL  6aaeb13a648f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ArchimedeanWhittakerDerivatives/ContinuousInfGL.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ArchimedeanWhittakerDerivatives/ContinuousInfGL.lean#L37-L40

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_f5.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ContinuousInfGL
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
open NumberField Matrix GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (E a)

theorem P2M_PositivityTheory_Rg_Cz_continuous_infGL__6aaeb13a648f : Continuous (infGL E a) := by sorry

alias «PositivityTheory».«Rg».«Cz».«continuous_infGL'» := P2M_PositivityTheory_Rg_Cz_continuous_infGL__6aaeb13a648f
