-- Prove2me | Theorems.hex_3a.hex_66.Thm_LateralTheory_E_MayerVietorisSequence_pull_inv_hom
-- name    : LateralTheory.E.MayerVietorisSequence.pull_inv_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:48:22.279916+00:00
-- url     : https://prove2.me/theorems/3a6637c4-9e0a-522e-8ced-101b2e666d99
-- title:
--   Mayer Vietoris Sequence: pull inv hom
-- statement:
--   The Mayer Vietoris Sequence construction uses the pull inv hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MayerVietorisSequence.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MayerVietorisSequence.lean#L29-L31

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MayerVietorisSequence
variable (R : Type) [CommRing R]

theorem LateralTheory.E.MayerVietorisSequence.pull_inv_hom {E E' : Spc} (e : E ⟶ E') [IsIso e] (F : Shv R) (n : ℤ) (x : H R E' F n) :
    pull R (inv e) F n (pull R e F n x) = x := by sorry
