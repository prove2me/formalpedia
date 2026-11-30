-- Prove2me | Theorems.hex_03.hex_bf.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_resTensorHom_cup
-- name    : GroundTheory.ProfCoh.cohomologyMapAlong_resTensorHom_cup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:31:42.337461+00:00
-- url     : https://prove2.me/theorems/03bf268f-eae3-50d0-8f94-69dcd46ab7b8
-- title:
--   Prof Coh: cohomology Map Along res Tensor Hom cup
-- statement:
--   The Prof Coh construction uses the cohomology Map Along res Tensor Hom cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Functoriality.lean#L88-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Functoriality.lean#L88-L103

import Mathlib
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct groupCohomology GroundTheory.GroupCoh
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
variable (φ : H →* G) (hφ : Continuous φ) {A B : Rep.{u} k G} {A' B' : Rep.{u} k H}
  [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep A'] [IsDiscreteRep B'] {p q n : ℕ}

theorem GroundTheory.ProfCoh.cohomologyMapAlong_resTensorHom_cup (f : Rep.res φ A ⟶ A') (g : Rep.res φ B ⟶ B')
    (h : p + q = n) (x : cohomology A p) (y : cohomology B q) :
    cohomologyMapAlong φ hφ (resTensorHom φ f g) n (cup h x y) =
      cup h (cohomologyMapAlong φ hφ f p x) (cohomologyMapAlong φ hφ g q y) := by sorry
