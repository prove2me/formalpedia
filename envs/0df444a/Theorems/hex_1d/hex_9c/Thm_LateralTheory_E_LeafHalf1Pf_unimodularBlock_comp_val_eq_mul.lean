-- Prove2me | Theorems.hex_1d.hex_9c.Thm_LateralTheory_E_LeafHalf1Pf_unimodularBlock_comp_val_eq_mul
-- name    : LateralTheory.E.LeafHalf1Pf.unimodularBlock_comp_val_eq_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:08.100263+00:00
-- url     : https://prove2.me/theorems/1d9ca5df-7b39-54a6-8a51-ba22d3a5bc07
-- title:
--   Leaf Half1 Pf: unimodular Block comp val eq mul
-- statement:
--   The Leaf Half1 Pf construction uses the unimodular Block comp val eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L63-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L63-L63

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf

theorem LateralTheory.E.LeafHalf1Pf.unimodularBlock_comp_val_eq_mul {a b : ℕ} {A : Type} [CommRing A] {u v w : U1 a b A} (f : u ⟶ v) (g : v ⟶ w) : (f ≫ g).1 = g.1 * f.1 := by sorry
