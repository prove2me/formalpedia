-- Prove2me | Theorems.hex_2c.hex_f0.Thm_LateralTheory_E_StdCoverPf_cover_mem
-- name    : LateralTheory.E.StdCoverPf.cover_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:02.925534+00:00
-- url     : https://prove2.me/theorems/2cf0c015-12f8-5a5e-9856-68d172f43367
-- title:
--   Std Cover Pf: cover mem
-- statement:
--   The Std Cover Pf construction uses the cover mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdCoverPf.lean#L20-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdCoverPf.lean#L20-L43

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_6e.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_StdCoverPf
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
open LateralTheory LateralTheory.E LateralTheory.E.StdCoverPf

theorem LateralTheory.E.StdCoverPf.cover_mem {S : Type} [CommRing S] (f g : S) (hfg : Ideal.span {f, g} = ⊤) :
    Sieve.ofArrows (Xs f g) (ι f g) ∈ Scheme.etaleTopology.{0} (Spec (CommRingCat.of S)) := by sorry
