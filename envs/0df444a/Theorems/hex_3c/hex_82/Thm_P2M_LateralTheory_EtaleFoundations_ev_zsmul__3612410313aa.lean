-- Prove2me | Theorems.hex_3c.hex_82.Thm_P2M_LateralTheory_EtaleFoundations_ev_zsmul__3612410313aa
-- name    : P2M_LateralTheory_EtaleFoundations_ev_zsmul__3612410313aa
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:40:58.105002+00:00
-- url     : https://prove2.me/theorems/3c826e14-7a98-50ba-90a9-3166f8b931a2
-- title:
--   P2 M Lateral Theory Etale Foundations ev zsmul  3612410313aa: P2 M Lateral Theory Etale Foundations ev zsmul  3612410313aa
-- statement:
--   The P2 M Lateral Theory Etale Foundations ev zsmul  3612410313aa construction uses the P2 M Lateral Theory Etale Foundations ev zsmul  3612410313aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipHomotopyPf.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipHomotopyPf.lean#L26-L29

import Definitions.hex_28.hex_e3.Def_Development_EtaleCohomology_TateTwists_CupflipAwFlipPf
import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations

theorem P2M_LateralTheory_EtaleFoundations_ev_zsmul__3612410313aa {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (α : Cochain ((chains R).obj E) I n) p s h U x
    (c : ℤ) : ev (c • α) p s h U x = c • ev α p s h U x := by sorry

alias «LateralTheory».«EtaleFoundations».«ev_zsmul'» := P2M_LateralTheory_EtaleFoundations_ev_zsmul__3612410313aa
