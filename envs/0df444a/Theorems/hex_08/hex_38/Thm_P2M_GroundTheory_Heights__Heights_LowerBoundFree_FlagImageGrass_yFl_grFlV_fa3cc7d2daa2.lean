-- Prove2me | Theorems.hex_08.hex_38.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_yFl_grFlV_fa3cc7d2daa2
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_yFl_grFlV_fa3cc7d2daa2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:22:12.632178+00:00
-- url     : https://prove2.me/theorems/0838b708-ca65-417b-8b42-ee1e6555f9f5
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass y Fl gr Fl V fa3cc7d2daa2: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass y Fl gr Fl V fa3cc7d2daa2
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass y Fl gr Fl V fa3cc7d2daa2 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass y Fl gr Fl V fa3cc7d2daa2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L78-L85

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 Matrix
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (hN : j + (N - j) = N)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_yFl_grFlV_fa3cc7d2daa2 (hj : 1 ≤ j) (hjN : j ≤ N - 1) (p : Σ _ : Fin (Fintype.card Ψ), PlIdx j (N - j)) :
    yFl Ψ N (grFlV Ψ N j hj hjN p) =
      algebraMap _ (ΩFl Ψ N) (colsOf (genTop Ψ N j hN ((Fintype.equivFin Ψ).symm p.1)) p.2).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagImageGrass».«yFl_grFlV» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_yFl_grFlV_fa3cc7d2daa2
