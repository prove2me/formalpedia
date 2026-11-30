-- Prove2me | Theorems.hex_35.hex_b6.Thm_P2M_Formalism_MainNotions_G_Joints_PlaneGramSpan_valS_zero__238785b13c33
-- name    : P2M_Formalism_MainNotions_G_Joints_PlaneGramSpan_valS_zero__238785b13c33
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:03:02.542548+00:00
-- url     : https://prove2.me/theorems/35b6a83e-f34f-577b-8772-cbb52a18a83d
-- title:
--   P2 M Formalism Main Notions G Joints Plane Gram Span val S zero  238785b13c33: P2 M Formalism Main Notions G Joints Plane Gram Span val S zero  238785b13c33
-- statement:
--   The P2 M Formalism Main Notions G Joints Plane Gram Span val S zero  238785b13c33 construction uses the P2 M Formalism Main Notions G Joints Plane Gram Span val S zero  238785b13c33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L162-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L162-L165

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem P2M_Formalism_MainNotions_G_Joints_PlaneGramSpan_valS_zero__238785b13c33 {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι) :
    valS LL S (0 : MvPolynomial (ι × Fin n) R) = ⊤ := by sorry

alias «Formalism».«MainNotions».«G».«Joints».«PlaneGramSpan».«valS_zero'» := P2M_Formalism_MainNotions_G_Joints_PlaneGramSpan_valS_zero__238785b13c33
