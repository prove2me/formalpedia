-- Prove2me | Theorems.hex_42.hex_5b.Thm_LateralTheory_E_TruncationCokernelLevelRelations_LvlRel_of
-- name    : LateralTheory.E.TruncationCokernelLevelRelations.LvlRel_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T17:14:11.937965+00:00
-- url     : https://prove2.me/theorems/425bd0a7-cbed-5f73-bf7d-3aa321464ec2
-- title:
--   Truncation Cokernel Level Relations: Lvl Rel of
-- statement:
--   The Truncation Cokernel Level Relations construction uses the Lvl Rel of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ArchimedeanCokernel.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ArchimedeanCokernel.lean#L15-L18

import Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
import Definitions.hex_7d.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_TruncKerPf
import Definitions.hex_9b.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent_DescLocOf
import Definitions.hex_aa.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_FiltrationLevelInjectivity
import Definitions.hex_61.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelIsomorphism
import Definitions.hex_93.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanCokernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.LeafGhostCut

theorem LateralTheory.E.TruncationCokernelLevelRelations.LvlRel_of : LateralTheory.E.FiltrationLevelInjectivity.LvlRel := by sorry
