-- Prove2me | Theorems.hex_15.hex_88.Thm_UpperTheory_V_KT_good
-- name    : UpperTheory.V.KT.good
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:10:32.02517+00:00
-- url     : https://prove2.me/theorems/15888f8a-0b6e-5b29-a0ef-a022afc7c80c
-- title:
--   KT: good
-- statement:
--   The KT construction uses the good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Imports.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Imports.lean#L10-L21

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rypos
import Definitions.hex_3f.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Locfin
import Definitions.hex_28.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_RynePlace
import Definitions.hex_7e.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Psdcone
import Definitions.hex_60.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped ComplexOrder

theorem UpperTheory.V.KT.good :
    ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ), ConeExtensionAcyclic.Good (qc L N) (Psd L N) := by sorry
