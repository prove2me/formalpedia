-- Prove2me | Theorems.hex_1d.hex_58.Thm_SheetDecomposition_exists_multilinear_gen
-- name    : SheetDecomposition.exists_multilinear_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:31:59.677121+00:00
-- url     : https://prove2.me/theorems/1d58a514-2161-5571-b099-0e4350a979ce
-- title:
--   Sheet Decomposition: exists multilinear gen
-- statement:
--   The Sheet Decomposition construction uses the exists multilinear gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushTestB.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushTestB.lean#L7-L18

import Definitions.hex_0a.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVerticalTwistGenDeg
import Definitions.hex_7c.hex_9a.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushTestB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SheetDecomposition
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel

theorem SheetDecomposition.exists_multilinear_gen {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {P : Ideal (MRing ι)} {d : ℕ} (hP : IsArithVar P (d + 1)) :
    ∃ F : MultilinearMap ℤ (fun _ : Fin d => K → ℤ) ℤ,
      ∀ bs, F bs = NumbersDVR.intNum ℚ (P.map (MvPolynomial.map (Int.castRingHom ℚ))) bs := by sorry
