-- Prove2me | Theorems.hex_01.hex_98.Thm_GlobalTheory_T_colonIdeal_frobenius_le_map_expand
-- name    : GlobalTheory.T.colonIdeal_frobenius_le_map_expand
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:40:47.753973+00:00
-- url     : https://prove2.me/theorems/019824fe-86ed-51d9-9426-1f36a45ba6e6
-- title:
--   T: colon Ideal frobenius le map expand
-- statement:
--   The T construction uses the colon Ideal frobenius le map expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColonIdealFrobeniusLeMapExpandStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ColonIdealFrobeniusLeMapExpandStatement.lean#L8-L9

import Mathlib
import Definitions.hex_3f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColonIdealFrobeniusLeMapExpand
import Definitions.hex_06.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMemA
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_c3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesExistsUniqueDecompOverFrobeniusLikeEnStatement
import Definitions.hex_82.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColonIdealFrobeniusLeMapExpandStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix GlobalTheory.LiftCoker
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.colonIdeal_frobenius_le_map_expand : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l : ℕ) [Fact l.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] (G : Matrix κ ι K⟦X⟧), colon O K (G.map (frob K l)) ≤ (colon O K G).map (PowerSeries.expand l (Fact.out : l.Prime).ne_zero) := by sorry
