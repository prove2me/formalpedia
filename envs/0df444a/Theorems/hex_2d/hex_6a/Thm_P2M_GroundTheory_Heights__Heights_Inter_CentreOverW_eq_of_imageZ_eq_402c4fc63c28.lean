-- Prove2me | Theorems.hex_2d.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_eq_of_imageZ_eq_402c4fc63c28
-- name    : P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_eq_of_imageZ_eq_402c4fc63c28
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:29:58.249127+00:00
-- url     : https://prove2.me/theorems/2d6a2e1c-d009-5b38-a093-9b28d0465060
-- title:
--   P2 M Ground Theory Heights  Heights Inter Centre Over W eq of image Z eq 402c4fc63c28: P2 M Ground Theory Heights  Heights Inter Centre Over W eq of image Z eq 402c4fc63c28
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Centre Over W eq of image Z eq 402c4fc63c28 construction uses the P2 M Ground Theory Heights  Heights Inter Centre Over W eq of image Z eq 402c4fc63c28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PCentreOverW.lean#L98-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PCentreOverW.lean#L98-L126

import Mathlib
import Definitions.hex_5a.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StCentreOverW
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PCentreOverW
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 PullbackElimination
open GroundTheory.Heights₂.Heights.Inter.CentreOverW
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_eq_of_imageZ_eq_402c4fc63c28 {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')} (hv : IsBlockMap κ v)
    {P' : Ideal (MRing ι')} {n : ℕ} (hP' : IsArithVar P' (n + 1)) (hQ : IsArithVar (imageZ v P') (n + 1))
    {y : Ideal (MRing ι')} (hy : IsMultiProjPrime y) (hPy : P' ≤ y) (h : imageZ v y = imageZ v P') : y = P' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«CentreOverW».«eq_of_imageZ_eq» := P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_eq_of_imageZ_eq_402c4fc63c28
