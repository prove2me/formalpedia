-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.MonoEpiPf.mono_iff_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:00.552118+00:00
-- url     : https://prove2.me/submissions/90c296fe-e603-44af-8fe9-9515176431ac

import Definitions.hex_c4.hex_5d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiSectionCriteria
import Definitions.hex_38.hex_7e.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiIffSectionsOfSeparation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.MonoEpiPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.MonoEpiPf
theorem _root_.solution {F G : Shv R} (φ : F ⟶ G) :
    Mono φ ↔ ∀ U, Function.Injective (Sec.map φ (U := U)) := by
  constructor
  · intro h U
    have : Mono φ.hom := (sheafToPresheaf _ _).map_mono φ
    have : Mono (φ.hom.app (op U)) := (NatTrans.mono_iff_mono_app _).1 this _
    exact (ModuleCat.mono_iff_injective _).1 this
  · intro h
    have : Mono φ.hom := by
      rw [NatTrans.mono_iff_mono_app]
      intro U
      induction U using Opposite.rec with | op U => ?_
      exact (ModuleCat.mono_iff_injective _).2 (h U)
    exact (sheafToPresheaf _ _).mono_of_mono_map this
end LateralTheory.EtaleFoundations.MonoEpiPf
