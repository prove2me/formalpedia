-- Prove2me | Theorems.hex_3a.hex_81.Thm_P2M_LateralTheory_CohomologicalPurity_pcok___apply_df8b64938929
-- name    : P2M_LateralTheory_CohomologicalPurity_pcok___apply_df8b64938929
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:30:29.035284+00:00
-- url     : https://prove2.me/theorems/3a81c3df-3311-466b-8d9e-ff99e9fbd060
-- title:
--   P2 M Lateral Theory Cohomological Purity pcok   apply df8b64938929: P2 M Lateral Theory Cohomological Purity pcok   apply df8b64938929
-- statement:
--   The P2 M Lateral Theory Cohomological Purity pcok   apply df8b64938929 construction uses the P2 M Lateral Theory Cohomological Purity pcok   apply df8b64938929 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L28-L35

import Definitions.hex_04.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPf
import Definitions.hex_c0.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPfSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_CohomologicalPurity_pcok___apply_df8b64938929 (R : Type) [CommRing R] {A' B' A B : PSh} (i' : A' ⟶ B') (i : A ⟶ B) (a : A' ⟶ A)
    (b : B' ⟶ B) (w : i' ≫ b = a ≫ i) (V : Scheme.{0}ᵒᵖ) (m : ((freeP R).obj B').obj V) :
    (pcok R i' i a b w).app V ((cokernel.π ((freeP R).map i')).app V m) =
      (cokernel.π ((freeP R).map i)).app V (((freeP R).map b).app V m) := by sorry

alias «LateralTheory».«CohomologicalPurity».«pcok_π_apply» := P2M_LateralTheory_CohomologicalPurity_pcok___apply_df8b64938929
