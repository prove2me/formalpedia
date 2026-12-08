-- Prove2me | Theorems.hex_03.hex_79.Thm_Formalism_MainNotions_ColumnSystems_Pf_testFlatAt1
-- name    : Formalism.MainNotions.ColumnSystems.Pf.testFlatAt1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:55:36.25261+00:00
-- url     : https://prove2.me/theorems/03792736-d152-5e76-8329-4e9bbfaf47bc
-- title:
--   Pf: test Flat At1
-- statement:
--   The Pf construction uses the test Flat At1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/PairedLiftAtOfIdentity.lean#L45-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/PairedLiftAtOfIdentity.lean#L45-L62

import Definitions.hex_5d.hex_19.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Beyond44OfRestRawTail
import Definitions.hex_d0.hex_b9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TestFlat
import Definitions.hex_ad.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SegFormZeroRight
import Definitions.hex_e7.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PairedLiftAtOfIdentity
import Theorems.hex_d9.hex_db.Thm_Formalism_L2_G_Model_dual_edge
import Theorems.hex_77.hex_35.Thm_Formalism_L2_G_Model_dual_edgeBasis
import Theorems.hex_68.hex_22.Thm_Formalism_L2_G_Model_edgeBasis
import Theorems.hex_9b.hex_a4.Thm_Formalism_L2_G_Model_pQ_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
open Formalism.GradedWeylDivisibility TF
open Formalism.L2.G.Model (dE dual_edgeBasis pQ_ne edgeBasis dual_edge Th0)

theorem Formalism.MainNotions.ColumnSystems.Pf.testFlatAt1 : TestFlatAt1 := by sorry
