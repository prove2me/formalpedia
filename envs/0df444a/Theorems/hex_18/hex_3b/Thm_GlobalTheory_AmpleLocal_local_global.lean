-- Prove2me | Theorems.hex_18.hex_3b.Thm_GlobalTheory_AmpleLocal_local_global
-- name    : GlobalTheory.AmpleLocal.local_global
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:09:46.561232+00:00
-- url     : https://prove2.me/theorems/183b3543-d850-4829-b1fb-de66830d85ec
-- title:
--   Ample Local: local global
-- statement:
--   The Ample Local construction uses the local global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsOneAddKill.lean#L165-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsOneAddKill.lean#L165-L238

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory GlobalTheory.AmpleLocal
variable {Z : Scheme.{0}}

theorem GlobalTheory.AmpleLocal.local_global {W : Z.Opens} (B : Subring (Fn Z)) (hB : B ≤ Reg W) {T : Type} (w : T → B)
    (hw : van B W ⊔ Ideal.span (Set.range w) = ⊤) (O : T → Z.Opens) (hO : ∀ t, IsLoc (O t) W (w t).1)
    (haff : ∀ t, IsAffineOpen (O t)) (hgen : ∀ t, Gen (O t) (insert (inv (w t).1) B)) :
    IsAffineOpen W ∧ Gen W B := by sorry
