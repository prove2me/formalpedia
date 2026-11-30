-- Prove2me | Theorems.hex_27.hex_c8.Thm_GlobalTheory_CechCmp_cechOneCochainToPosetCochain_mem_cocycles
-- name    : GlobalTheory.CechCmp.cechOneCochainToPosetCochain_mem_cocycles
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:16:55.083049+00:00
-- url     : https://prove2.me/theorems/27c88daf-06f7-4f30-bff4-760158187591
-- title:
--   Cech Cmp: cech One Cochain To Poset Cochain mem cocycles
-- statement:
--   The Cech Cmp construction uses the cech One Cochain To Poset Cochain mem cocycles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechOneCochainToPosetCochainMemCocycles.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechOneCochainToPosetCochainMemCocycles.lean#L10-L31

import Mathlib
import Definitions.hex_b5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictCapFBijective
import Definitions.hex_cc.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechOneCochainToPosetCochainMemCocycles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KS (rsT IsCoc IsCob)
open GlobalTheory.CatCoh GlobalTheory.CechDR GlobalTheory.CechCmp
open GlobalTheory GlobalTheory.CechCmp

theorem GlobalTheory.CechCmp.cechOneCochainToPosetCochain_mem_cocycles : ∀ (I : Type) [Finite I] (X : Scheme.{0}) (R : Type) [CommRing R] (s : X ⟶ Sp R) (U : I → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hinf : ∀ V W : X.Opens, IsAffineOpen V → IsAffineOpen W → IsAffineOpen (V ⊓ W)), ∀ c : GlobalTheory.KS.C1 U, IsCoc U c → toPos s U hU hinf c ∈ Z1 (capF s U hU hinf) := by sorry
