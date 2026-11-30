-- Prove2me | Theorems.hex_44.hex_71.Thm_GlobalTheory_T_ringHom_ker_eq_iff_frobeniusTwist
-- name    : GlobalTheory.T.ringHom_ker_eq_iff_frobeniusTwist
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:59:59.963213+00:00
-- url     : https://prove2.me/theorems/447151af-74c1-52ab-ae82-1d3163382ee0
-- title:
--   T: ring Hom ker eq iff frobenius Twist
-- statement:
--   The T construction uses the ring Hom ker eq iff frobenius Twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomKerEqIffFrobeniusTwistStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomKerEqIffFrobeniusTwistStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomKerEqIffFrobeniusTwist
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_05.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomKerEqIffFrobeniusTwistStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ringHom_ker_eq_iff_frobeniusTwist : ∀ (R k : Type) [CommRing R] [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (f : R →+* k) (h : ℕ), 0 < h → Nat.card (R ⧸ RingHom.ker f) = p ^ h → (∀ x : k, x ^ p ^ h = x → ∃ a, f a = x) ∧ ∃ F : ZMod h → (R →+* k), (∀ s a, F s a = f a ^ p ^ s.val) ∧ (∀ s a, F (s + 1) a = F s a ^ p) ∧ Function.Injective F ∧ ∀ g : R →+* k, RingHom.ker g = RingHom.ker f ↔ ∃ s, F s = g := by sorry
