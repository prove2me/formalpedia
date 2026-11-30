-- Prove2me | Theorems.hex_0f.hex_00.Thm_LateralTheory_EtaleFoundations_MonoEpiPf_inj_iff_loc
-- name    : LateralTheory.EtaleFoundations.MonoEpiPf.inj_iff_loc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:22:02.32105+00:00
-- url     : https://prove2.me/theorems/0f006e38-e2bf-597e-b845-01acdf0140ee
-- title:
--   Mono Epi Pf: inj iff loc
-- statement:
--   The Mono Epi Pf construction uses the inj iff loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafMonoEpiIffSectionsOfSeparation.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafMonoEpiIffSectionsOfSeparation.lean#L37-L49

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

theorem LateralTheory.EtaleFoundations.MonoEpiPf.inj_iff_loc {F G : Shv R} (φ : F ⟶ G) :
    (∀ U, Function.Injective (Sec.map φ (U := U))) ↔
      ∀ U (a : Sec F U), Sec.map φ a = 0 → Loc U fun _ g => Sec.res g a = 0 := by sorry
