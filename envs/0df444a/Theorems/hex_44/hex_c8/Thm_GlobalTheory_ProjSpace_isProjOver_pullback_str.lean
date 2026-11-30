-- Prove2me | Theorems.hex_44.hex_c8.Thm_GlobalTheory_ProjSpace_isProjOver_pullback_str
-- name    : GlobalTheory.ProjSpace.isProjOver_pullback_str
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:52:35.025501+00:00
-- url     : https://prove2.me/theorems/44c82a95-9237-40a2-a6a4-cbaafa1c3ef8
-- title:
--   Proj Space: is Proj Over pullback str
-- statement:
--   The Proj Space construction uses the is Proj Over pullback str property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverOfIsPullback.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverOfIsPullback.lean#L20-L23

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory GlobalTheory.ProjSpace

theorem GlobalTheory.ProjSpace.isProjOver_pullback_str (R : Type) [CommRing R] (N M : ℕ) :
    IsProjOver (pullback.fst (PSpace.str R N) (PSpace.str R M) ≫ PSpace.str R N) := by sorry
