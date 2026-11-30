-- Prove2me | Theorems.hex_18.hex_8d.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_pow_nzd
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.pow_nzd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:27:34.536078+00:00
-- url     : https://prove2.me/theorems/188d315b-a0c7-55c4-947a-3898dea49860
-- title:
--   Torsion Bound Cyclotomic: pow nzd
-- statement:
--   The Torsion Bound Cyclotomic construction uses the pow nzd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MapmapSubOne.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MapmapSubOne.lean#L14-L18

import Definitions.hex_fe.hex_6e.Def_Formalism_WachLatticeTwists_HodgeTateChains_StatWChain
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Definitions.hex_f9.hex_2b.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MapmapSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.pow_nzd {R : Type} [CommRing R] {y : R} (h : ∀ a : R, y * a = 0 → a = 0) (k : ℕ) :
    ∀ a : R, y ^ k * a = 0 → a = 0 := by sorry
