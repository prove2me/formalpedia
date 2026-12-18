-- Prove2me | Theorems.hex_36.hex_a4.Thm_Formalism_L2_G_RelativeIndexFlags_blockRationality_holds
-- name    : Formalism.L2.G.RelativeIndexFlags.blockRationality_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:34:32.267025+00:00
-- url     : https://prove2.me/theorems/36a4a7a8-a837-569c-b1ed-93896656d9ae
-- title:
--   Relative Index Flags: block Rationality holds
-- statement:
--   The Relative Index Flags construction uses the block Rationality holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan.lean#L16-L18

import Definitions.hex_8b.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentHolds
import Definitions.hex_c7.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_ColSpanMulUnit
import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Definitions.hex_46.hex_fa.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieFin
import Definitions.hex_aa.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_BlockRationalityField
import Definitions.hex_11.hex_92.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BlockRatReal
import Definitions.hex_3c.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms Formalism.L2.G.Cmp Formalism.L2.Herm
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar

theorem Formalism.L2.G.RelativeIndexFlags.blockRationality_holds : Formalism.L2.G.BlockRationalityField := by sorry
