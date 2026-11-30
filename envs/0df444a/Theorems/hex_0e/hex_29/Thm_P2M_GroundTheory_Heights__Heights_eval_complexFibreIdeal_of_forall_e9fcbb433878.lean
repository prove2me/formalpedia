-- Prove2me | Theorems.hex_0e.hex_29.Thm_P2M_GroundTheory_Heights__Heights_eval_complexFibreIdeal_of_forall_e9fcbb433878
-- name    : P2M_GroundTheory_Heights__Heights_eval_complexFibreIdeal_of_forall_e9fcbb433878
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T04:47:07.019005+00:00
-- url     : https://prove2.me/theorems/0e2996a6-2af4-4f62-9ece-491343f96642
-- title:
--   P2 M Ground Theory Heights  Heights eval complex Fibre Ideal of forall e9fcbb433878: P2 M Ground Theory Heights  Heights eval complex Fibre Ideal of forall e9fcbb433878
-- statement:
--   The P2 M Ground Theory Heights  Heights eval complex Fibre Ideal of forall e9fcbb433878 construction uses the P2 M Ground Theory Heights  Heights eval complex Fibre Ideal of forall e9fcbb433878 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeSheetParam.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeSheetParam.lean#L42-L52

import Mathlib
import Definitions.hex_4b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeSheetParam
import Definitions.hex_40.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeSheetCover
import Definitions.hex_42.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeProjHyperplaneNull
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_b7.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeSheetParam
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix Filter Topology Set
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsGoodProj IsSheet fibre segre mcPts
  IsMultiHomogIdeal mcPts_smul)
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_eval_complexFibreIdeal_of_forall_e9fcbb433878 {P : Ideal (MRing (PBlk n))} {z' : (Σ k, PBlk n k) → ℂ}
    (hz : ∀ f ∈ P, eval z' (map (Int.castRingHom ℂ) f) = 0) :
    ∀ q ∈ complexFibreIdeal P, eval (fun i => z' ⟨(), i⟩) q = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«eval_complexFibreIdeal_of_forall» := P2M_GroundTheory_Heights__Heights_eval_complexFibreIdeal_of_forall_e9fcbb433878
