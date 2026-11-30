-- Prove2me | solution 1 for GlobalTheory.Glue.EvInj.key_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:11:30.285146+00:00
-- url     : https://prove2.me/submissions/4a621744-4f38-4825-ae10-fce2541d9026

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueLinearDisjointnessCoeffLtOneStatement
import Definitions.hex_e9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElementsStatement
import Definitions.hex_30.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamifiedDivisibilityOfUnramifiedDivisibilityStatement
import Definitions.hex_80.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnit
import Theorems.hex_02.hex_62.Thm_GlobalTheory_Glue_EvInj_S_mul
import Theorems.hex_f7.hex_93.Thm_GlobalTheory_Glue_EvInj_S_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.EvInj
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable (v : Valuation Ω ℝ≥0)
namespace GlobalTheory.Glue.EvInj
theorem _root_.solution (hp0 : 0 < v (p : Ω)) (hp1 : v (p : Ω) < 1) (ψ : O0 p →+* Ω) {E F : ℕ} (π : Ω) (κ : Fin F → Ω)
    (hπ : v π ≤ 1) (hκ : ∀ j, v (κ j) ≤ 1) (hψ : ∀ y, v (ψ y) ≤ 1)
    (K1 : ∀ b : Fin F → Fin E → Lau p, v (S ψ π κ b) ≤ v (p : Ω) → ∀ j s, (p : Lau p) ∣ b j s) :
    ∀ (k : ℕ) (b : Fin F → Fin E → Lau p), v (S ψ π κ b) ≤ v (p : Ω) ^ k ↔ ∀ j s, (p : Lau p) ^ k ∣ b j s := by
  intro k
  induction k with
  | zero => intro b; simpa using S_le_one v ψ π κ hπ hκ hψ b
  | succ k ih =>
    intro b
    constructor
    · intro h
      have h1 : ∀ j s, (p : Lau p) ∣ b j s :=
        K1 b (h.trans (pow_le_of_le_one zero_le' hp1.le (Nat.succ_ne_zero k)))
      choose b' hb' using h1
      have hb : b = fun j s => (p : Lau p) ^ 1 * b' j s := by
        funext j s; rw [pow_one]; exact hb' j s
      rw [hb, S_mul, map_mul, map_pow, pow_one, pow_succ'] at h
      have h2 : v (S ψ π κ b') ≤ v (p : Ω) ^ k := le_of_mul_le_mul_left h hp0
      intro j s
      rw [hb' j s, pow_succ']
      exact mul_dvd_mul_left _ ((ih b').1 h2 j s)
    · intro h
      choose b' hb' using h
      have hb : b = fun j s => (p : Lau p) ^ (k + 1) * b' j s := by
        funext j s; exact hb' j s
      rw [hb, S_mul, map_mul, map_pow]
      exact mul_le_of_le_one_right zero_le' (S_le_one v ψ π κ hπ hκ hψ b')
end GlobalTheory.Glue.EvInj
