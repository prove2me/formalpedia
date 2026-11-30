-- Prove2me | Theorems.hex_2e.hex_80.Thm_Formalism_MainNotions_G_Joints_wedgeR_hom
-- name    : Formalism.MainNotions.G.Joints.wedgeR_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:50:37.725872+00:00
-- url     : https://prove2.me/theorems/2e804064-ae6a-5d62-b3e2-8e05416ad82e
-- title:
--   Joints: wedge R hom
-- statement:
--   The Joints construction uses the wedge R hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L614-L619
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L614-L619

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
variable {R : Type*} [CommRing R] {N n : ℕ} {de : Fin N → ℕ} {F G : MvPolynomial (Fin N × Fin n) R}

theorem Formalism.MainNotions.G.Joints.wedgeR_hom (j0 : Fin N) (K : Finset (Fin n) → MvPolynomial (Fin N × Fin n) R) (hK : ∀ J, HomD de (K J))
    (J : Finset (Fin n)) : HomD (fun i => (if i = j0 then 1 else 0) + de i) (wedgeR (letVec R j0) K J) := by sorry
