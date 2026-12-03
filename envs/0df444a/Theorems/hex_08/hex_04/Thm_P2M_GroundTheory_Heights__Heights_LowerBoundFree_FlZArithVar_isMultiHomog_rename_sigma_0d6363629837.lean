-- Prove2me | Theorems.hex_08.hex_04.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZArithVar_isMultiHomog_rename_sigma_0d6363629837
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZArithVar_isMultiHomog_rename_sigma_0d6363629837
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:00:00.910983+00:00
-- url     : https://prove2.me/theorems/0804ca32-4839-58e2-accd-20c9cf4c1676
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZArith Var is Multi Homog rename sigma 0d6363629837: P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZArith Var is Multi Homog rename si
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZArith Var is Multi Homog rename sigma 0d6363629837 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZArith Var is Multi Homog rename sigma 0d6363629837 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlZArithVar.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlZArithVar.lean#L22-L35

import Mathlib
import Definitions.hex_ab.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZArithVar
import Definitions.hex_1c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZIdealEqCoord
import Definitions.hex_00.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagArithVar
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_ce.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlZArithVar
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlZArithVar
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZArithVar_isMultiHomog_rename_sigma_0d6363629837 (e : ∀ k, ι k ≃ ι' k) {g : MRing ι} {a : K → ℕ}
    (hg : ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog g a) :
    ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog (rename (Equiv.sigmaCongrRight e) g : MRing ι') a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlZArithVar».«isMultiHomog_rename_sigma» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZArithVar_isMultiHomog_rename_sigma_0d6363629837
