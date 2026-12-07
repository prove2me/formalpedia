-- Prove2me | solution 1 for GlobalTheory.T.markedFieldPairs_equiv_definiteFieldPairs_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:45:48.55448+00:00
-- url     : https://prove2.me/submissions/2fa3a65c-99f6-4151-aac9-4cd6fbe1a257

import Mathlib
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedFieldPairsEquivDefiniteFieldPairsOdd
import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_0d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedFieldPairsEquivDefiniteFieldPairsOddStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_7a.hex_9c.Thm_GlobalTheory_LKDef_cls_equiv_dcls_irr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), G.a = 1 → Odd G.n → ∀ (sel : Polynomial G.F → ℂ), IsSel G sel → ∃ e : {q : Cls G // Irreducible (Quot.out q).pol ∧ (Quot.out q).Mark (sel (Quot.out q).pol)} ≃ {q : DCls G // Irreducible (Quot.out q).pol}, ∀ q, (Quot.out (e q).1).pol = (Quot.out q.1).pol ∧ ∀ (Kf : Subgroup G.GAf) (f : G.GAf → ℂ) (r : ℕ) (K : Subgroup (Gr G r)) (φ : Gr G r → ℂ), 0 < r → (∀ k ∈ Kf, ∀ g, f (k⁻¹ * g * k) = f g) → (∀ k ∈ K, ∀ g, φ (k⁻¹ * g * sigG G r k) = φ g) → (Quot.out (e q).1).term Kf f r K φ = (Quot.out q.1).term Kf f r K φ := by
  first | (exact @GlobalTheory.LKDef.cls_equiv_dcls_irr) | (exact GlobalTheory.LKDef.cls_equiv_dcls_irr) | (intros; apply GlobalTheory.LKDef.cls_equiv_dcls_irr <;> assumption)
end _root_.GlobalTheory.T
