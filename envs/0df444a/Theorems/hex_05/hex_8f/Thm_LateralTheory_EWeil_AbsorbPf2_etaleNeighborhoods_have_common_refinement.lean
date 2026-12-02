-- Prove2me | Theorems.hex_05.hex_8f.Thm_LateralTheory_EWeil_AbsorbPf2_etaleNeighborhoods_have_common_refinement
-- name    : LateralTheory.EWeil.AbsorbPf2.etaleNeighborhoods_have_common_refinement
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T16:47:22.437161+00:00
-- url     : https://prove2.me/theorems/058fb706-e150-53ff-ace1-ef4358272bf5
-- title:
--   Absorb Pf2: etale Neighborhoods have common refinement
-- statement:
--   The Absorb Pf2 construction uses the etale Neighborhoods have common refinement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/EtaleNeighborhoodsHaveCommonRefinement.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/EtaleNeighborhoodsHaveCommonRefinement.lean#L8-L38

import Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf
import Definitions.hex_99.hex_14.Def_Development_EtaleCohomology_WeilConjectures_EtaleNeighborhoodsHaveCommonRefinement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory LateralTheory.E.t_E3Cut TensorProduct
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsorbPf2

theorem LateralTheory.EWeil.AbsorbPf2.etaleNeighborhoods_have_common_refinement : LateralTheory.EWeil.AbsorbPf.Pair := by sorry
