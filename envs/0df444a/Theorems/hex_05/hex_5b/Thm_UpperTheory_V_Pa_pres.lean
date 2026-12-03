-- Prove2me | Theorems.hex_05.hex_5b.Thm_UpperTheory_V_Pa_pres
-- name    : UpperTheory.V.Pa.pres
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:04:36.690065+00:00
-- url     : https://prove2.me/theorems/055bdd39-9290-587d-b1a7-f864f82669c8
-- title:
--   Pa: pres
-- statement:
--   The Pa construction uses the pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/AlCSmul.lean#L12-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/AlCSmul.lean#L12-L147

import Definitions.hex_ab.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EpC
import Definitions.hex_0a.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_LinAlg
import Definitions.hex_cf.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_FirstOrderLiftConstantPart
import Definitions.hex_2e.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_Claim2
import Definitions.hex_87.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_DualEx
import Definitions.hex_59.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_TpDual
import Definitions.hex_ed.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_ExistsSemilinearFunctionalNonzero
import Definitions.hex_cb.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_LiftsSub
import Definitions.hex_ff.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_AlSel
import Definitions.hex_73.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_AlCSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa

theorem UpperTheory.V.Pa.pres :
    ∀ (l : ℕ) [Fact l.Prime] (S : Ctx l), ∀ D0, SelmerRankBoundLaurent S.h S.k D0 → EvenCocyclesLiftLaurent S.h S.k → SelmerSpannedByKappaLaurent S.h S.k → S.Pres D0 := by sorry
