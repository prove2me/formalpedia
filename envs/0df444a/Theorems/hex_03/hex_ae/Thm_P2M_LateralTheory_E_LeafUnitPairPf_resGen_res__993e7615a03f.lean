-- Prove2me | Theorems.hex_03.hex_ae.Thm_P2M_LateralTheory_E_LeafUnitPairPf_resGen_res__993e7615a03f
-- name    : P2M_LateralTheory_E_LeafUnitPairPf_resGen_res__993e7615a03f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:41:29.952439+00:00
-- url     : https://prove2.me/theorems/03ae9b2f-c6ae-5ebc-b296-18606ccf51c2
-- title:
--   P2 M Lateral Theory E Leaf Unit Pair Pf res Gen res  993e7615a03f: P2 M Lateral Theory E Leaf Unit Pair Pf res Gen res  993e7615a03f
-- statement:
--   The P2 M Lateral Theory E Leaf Unit Pair Pf res Gen res  993e7615a03f construction uses the P2 M Lateral Theory E Leaf Unit Pair Pf res Gen res  993e7615a03f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitPairPf.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitPairPf.lean#L9-L22

import Definitions.hex_08.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRingUnitPf
import Definitions.hex_0b.hex_bd.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitPairPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitPairPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafRingUnitPf

theorem P2M_LateralTheory_E_LeafUnitPairPf_resGen_res__993e7615a03f {q : ℕ} (i : ℤ) {V U : Scheme.{0}} (g : V ⟶ U) (ζ : Prim q Γ(U, ⊤)) :
    Sec.res g (resGen i ζ) = resGen i (ζ.map g.appTop.hom) := by sorry

alias «LateralTheory».«E».«LeafUnitPairPf».«resGen_res'» := P2M_LateralTheory_E_LeafUnitPairPf_resGen_res__993e7615a03f
