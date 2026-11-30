-- Prove2me | solution 1 for GlobalTheory.KZ.BettiB.btZ_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:34.392476+00:00
-- url     : https://prove2.me/submissions/8f19623f-c12c-4857-840e-93e8a220005d

import Mathlib
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_c2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiKummerRelationPadicSmul
import Theorems.hex_83.hex_44.Thm_GlobalTheory_KZ_BettiB_kum_smul
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.BettiB
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.BettiB
theorem _root_.solution (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime] (r : ℤ_[l]) (b : X.Fn l)
    (c : Gam N l → MvPolynomial (Fin 2) ℤ_[l]) (h : BtZ X N l b c) : BtZ X N l (r • b) (r • c) := by
  intro n u
  obtain ⟨χ, hχ, M, hM, hc⟩ := h n u
  refine ⟨fun δ => PadicInt.toZModPow n r * χ δ, kum_smul X l n r hχ, M, hM, fun δ hd => ?_⟩
  have := hc δ hd
  simp only [Pi.smul_apply, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, MvPolynomial.eval_C]
  rw [this]
end GlobalTheory.KZ.BettiB
