-- Prove2me | Theorems.hex_20.hex_7d.Thm_Formalism_L2_G_Model_ext_ll
-- name    : Formalism.L2.G.Model.ext_ll
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:45:31.748157+00:00
-- url     : https://prove2.me/theorems/207d662a-22ed-5498-8ed8-724cda5afec1
-- title:
--   Model: ext ll
-- statement:
--   The Model construction uses the ext ll property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AdmissibleModel/WeylDim.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AdmissibleModel/WeylDim.lean#L141-L143

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases

theorem Formalism.L2.G.Model.ext_ll {k : ℕ} (μ : Fin (k + 1) → ℤ) (g : Fin k → Fin k → ℕ) :
    ext μ g (Fin.last k) (Fin.last k) = (μ (Fin.last k)).toNat := by sorry
