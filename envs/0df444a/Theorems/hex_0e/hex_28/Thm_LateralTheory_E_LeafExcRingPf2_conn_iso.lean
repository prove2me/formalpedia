-- Prove2me | Theorems.hex_0e.hex_28.Thm_LateralTheory_E_LeafExcRingPf2_conn_iso
-- name    : LateralTheory.E.LeafExcRingPf2.conn_iso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:06.533151+00:00
-- url     : https://prove2.me/theorems/0e288baa-c7c0-560c-8145-3acc5916f104
-- title:
--   Leaf Exc Ring Pf2: conn iso
-- statement:
--   The Leaf Exc Ring Pf2 construction uses the conn iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExcRingOf.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExcRingOf.lean#L13-L27

import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
import Definitions.hex_60.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcRingPf2
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf

theorem LateralTheory.E.LeafExcRingPf2.conn_iso (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {P Q E : Spc} (e : P ≅ Q) (p : P ⟶ E) (q : Q ⟶ E)
    (h : e.hom ≫ q = p) : Conn R F c p ↔ Conn R F c q := by sorry
