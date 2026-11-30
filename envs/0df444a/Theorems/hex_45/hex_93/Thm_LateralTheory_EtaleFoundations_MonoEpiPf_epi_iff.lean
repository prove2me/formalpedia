-- Prove2me | Theorems.hex_45.hex_93.Thm_LateralTheory_EtaleFoundations_MonoEpiPf_epi_iff
-- name    : LateralTheory.EtaleFoundations.MonoEpiPf.epi_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:22:03.119492+00:00
-- url     : https://prove2.me/theorems/459368ce-382c-5aef-ab9e-89a26785598e
-- title:
--   Mono Epi Pf: epi iff
-- statement:
--   The Mono Epi Pf construction uses the epi iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafMonoEpiIffSectionsOfSeparation.lean#L51-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafMonoEpiIffSectionsOfSeparation.lean#L51-L64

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

theorem LateralTheory.EtaleFoundations.MonoEpiPf.epi_iff {F G : Shv R} (φ : F ⟶ G) :
    Epi φ ↔ ∀ U (b : Sec G U), Loc U fun V g => ∃ a : Sec F V, Sec.map φ a = Sec.res g b := by sorry
