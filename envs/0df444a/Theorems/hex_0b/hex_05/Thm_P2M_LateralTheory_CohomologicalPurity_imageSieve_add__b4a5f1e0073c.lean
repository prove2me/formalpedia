-- Prove2me | Theorems.hex_0b.hex_05.Thm_P2M_LateralTheory_CohomologicalPurity_imageSieve_add__b4a5f1e0073c
-- name    : P2M_LateralTheory_CohomologicalPurity_imageSieve_add__b4a5f1e0073c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:13.32448+00:00
-- url     : https://prove2.me/theorems/0b054052-54b9-5f34-8ec2-f30f96628382
-- title:
--   P2 M Lateral Theory Cohomological Purity image Sieve add  b4a5f1e0073c: P2 M Lateral Theory Cohomological Purity image Sieve add  b4a5f1e0073c
-- statement:
--   The P2 M Lateral Theory Cohomological Purity image Sieve add  b4a5f1e0073c construction uses the P2 M Lateral Theory Cohomological Purity image Sieve add  b4a5f1e0073c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L10-L14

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

theorem P2M_LateralTheory_CohomologicalPurity_imageSieve_add__b4a5f1e0073c {F G : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} (f : F ⟶ G) {T : Scheme.{0}}
    (s₁ s₂ : G.obj (op T)) :
    Presheaf.imageSieve f s₁ ⊓ Presheaf.imageSieve f s₂ ≤ Presheaf.imageSieve f (s₁ + s₂) := by sorry

alias «LateralTheory».«CohomologicalPurity».«imageSieve_add'» := P2M_LateralTheory_CohomologicalPurity_imageSieve_add__b4a5f1e0073c
