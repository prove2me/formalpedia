-- Prove2me | Theorems.hex_1f.hex_52.Thm_Formalism_MainNotions_G_Joints_polProj_glAct
-- name    : Formalism.MainNotions.G.Joints.polProj_glAct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:11:52.366935+00:00
-- url     : https://prove2.me/theorems/1f52f519-0383-5f22-8a64-e23c6a3373d1
-- title:
--   Joints: pol Proj gl Act
-- statement:
--   The Joints construction uses the pol Proj gl Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1414-L1441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1414-L1441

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
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}

theorem Formalism.MainNotions.G.Joints.polProj_glAct [Fintype ι] (d : ι → ℕ) (LL : Letters ι) (S : Set ι) (a b : Fin r)
    (F : MvPolynomial (ι × Fin r) K) : polProj K d (glAct K LL S a b F) = glAct K LL S a b (polProj K d F) := by sorry
