-- Prove2me | Theorems.hex_41.hex_01.Thm_PositivityTheory_ResPlug_BlowupCentre_eq_some_and_not_of_bind_ite_eq_some
-- name    : PositivityTheory.ResPlug.BlowupCentre.eq_some_and_not_of_bind_ite_eq_some
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:59:13.152091+00:00
-- url     : https://prove2.me/theorems/410188fd-91c9-5b33-8529-1b9d2e8bd9ab
-- title:
--   Blowup Centre: eq some and not of bind ite eq some
-- statement:
--   The Blowup Centre construction uses the eq some and not of bind ite eq some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/ExistsFinsetComapProdIdealEqSpanProdCoord.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/ExistsFinsetComapProdIdealEqSpanProdCoord.lean#L17-L27

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_fe.hex_90.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsClopen
import Definitions.hex_85.hex_ae.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsChartNormalization
import Definitions.hex_05.hex_79.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf
import Definitions.hex_09.hex_a3.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_ExistsFinsetComapProdIdealEqSpanProdCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.BlowupCentre
open FunctorialResolution FunctorialResolution.EmbeddedResolution

theorem PositivityTheory.ResPlug.BlowupCentre.eq_some_and_not_of_bind_ite_eq_some {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {o : Option (Fin n)} {j : Fin n}
    (h : o.bind (fun j0 => if P j0 then none else some j0) = some j) : o = some j ∧ ¬ P j := by sorry
