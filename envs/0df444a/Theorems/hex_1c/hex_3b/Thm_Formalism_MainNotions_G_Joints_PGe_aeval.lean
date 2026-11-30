-- Prove2me | Theorems.hex_1c.hex_3b.Thm_Formalism_MainNotions_G_Joints_PGe_aeval
-- name    : Formalism.MainNotions.G.Joints.PGe_aeval
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:32:41.023454+00:00
-- url     : https://prove2.me/theorems/1c3bb22e-3ad5-5dc3-b588-47858a436bd9
-- title:
--   Joints: PGe aeval
-- statement:
--   The Joints construction uses the PGe aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L935-L940
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L935-L940

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {B : Type*} [CommRing B]
variable {σ : Type*}

theorem Formalism.MainNotions.G.Joints.PGe_aeval {k : ℤ} (g : σ → MvPolynomial σ (LaurentPolynomial B)) (hg : ∀ v, PGe 0 (g v))
    (H : MvPolynomial σ (LaurentPolynomial B)) (hH : PGe k H) : PGe k (aeval g H) := by sorry
