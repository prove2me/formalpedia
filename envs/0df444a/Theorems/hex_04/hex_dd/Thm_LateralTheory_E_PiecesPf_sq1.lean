-- Prove2me | Theorems.hex_04.hex_dd.Thm_LateralTheory_E_PiecesPf_sq1
-- name    : LateralTheory.E.PiecesPf.sq1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:22.884734+00:00
-- url     : https://prove2.me/theorems/04dd5d95-890f-4de8-9a5a-9e3cc9b90fc7
-- title:
--   Pieces Pf: sq1
-- statement:
--   The Pieces Pf construction uses the sq1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PiecesPf.lean#L8-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PiecesPf.lean#L8-L40

import Definitions.hex_5f.hex_b0.Def_Development_EtaleCohomology_EtaleSheaves_FinEtSectionPf
import Definitions.hex_92.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_PiecesPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.PiecesPf

theorem LateralTheory.E.PiecesPf.sq1 {T S C' C : Type} [CommRing T] [CommRing S] [CommRing C'] [CommRing C]
    (a : T →+* C') (π : T →+* S) (ρ : C' →+* C) (b : S →+* C) (hρ : Function.Surjective ρ) (hπ : Function.Surjective π)
    (hcomm : ρ.comp a = b.comp π) (hker : RingHom.ker ρ = (RingHom.ker π).map a) :
    IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom π) (CommRingCat.ofHom ρ) (CommRingCat.ofHom b) := by sorry
