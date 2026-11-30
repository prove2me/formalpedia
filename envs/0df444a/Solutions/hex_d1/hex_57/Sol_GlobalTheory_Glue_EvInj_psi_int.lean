-- Prove2me | solution 1 for GlobalTheory.Glue.EvInj.psi_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:08:05.999688+00:00
-- url     : https://prove2.me/submissions/e5815eb3-28df-4f0b-8313-d06cb628755d

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueLinearDisjointnessCoeffLtOneStatement
import Definitions.hex_e9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElementsStatement
import Definitions.hex_30.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamifiedDivisibilityOfUnramifiedDivisibilityStatement
import Definitions.hex_80.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnit
import Theorems.hex_5f.hex_e1.Thm_GlobalTheory_K5_Basic_qq_pow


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
namespace GlobalTheory.Glue.EvInj
theorem _root_.solution {T : GlobalTheory.K5.Tower p Ω} {n : ℕ} {ψ : O0 p →+* Ω} (h : IsReb T n ψ) (y : O0 p) :
    IsInt p (ψ y) := by
  have hq : IsIntegral (O0 p) (T.qq n) := by
    refine IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos n) ?_
    rw [GlobalTheory.K5.Basic.qq_pow]; exact isIntegral_algebraMap
  have hm : ψ y ∈ ψ.range := ⟨y, rfl⟩
  rw [h.rng, Subalgebra.mem_toSubring] at hm
  exact adjoin_le_integralClosure hq hm
end GlobalTheory.Glue.EvInj
