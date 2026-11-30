-- Prove2me | Theorems.hex_38.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isProjVarF_map_of_isArithVar_8e4f09670e35
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isProjVarF_map_of_isArithVar_8e4f09670e35
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:28:24.460136+00:00
-- url     : https://prove2.me/theorems/382d1438-1b0e-5bb7-bde6-94fafe9262cd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Proj Var F map of is Arith Var 8e4f09670e35: P2 M Ground Theory Heights  Heights Hilbert Samuel is Proj Var F map of is Arith Var 8e4f09670e35
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Proj Var F map of is Arith Var 8e4f09670e35 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Proj Var F map of is Arith Var 8e4f09670e35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsLinearIndependentOfGenerates.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsLinearIndependentOfGenerates.lean#L14-L19

import Mathlib
import Definitions.hex_cc.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefFibresAmple
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_69.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsLinearIndependentOfGenerates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isProjVarF_map_of_isArithVar_8e4f09670e35 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {P : Ideal (MRing ι)} {D : ℕ} (hP : IsArithVar P (D + 1)) :
    IsProjVarF (P.map (MvPolynomial.map (Int.castRingHom ℚ))) D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isProjVarF_map_of_isArithVar» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isProjVarF_map_of_isArithVar_8e4f09670e35
