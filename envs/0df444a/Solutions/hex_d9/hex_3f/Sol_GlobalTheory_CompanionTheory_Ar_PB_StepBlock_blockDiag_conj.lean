-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepBlock.blockDiag_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:01:01.65287+00:00
-- url     : https://prove2.me/submissions/e00c357e-5363-47ee-af29-fea729e42cae

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepBlock
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepBlock
theorem _root_.solution {j : ℕ} {h G : Matrix (Fin N) (Fin N) ℂ} (hh : IsBlockDiag j h) (hG : IsBlockDiag j G) :
    IsBlockDiag j (hᴴ * G * h) := by
  have mul : ∀ {A B : Matrix (Fin N) (Fin N) ℂ}, IsBlockDiag j A → IsBlockDiag j B → IsBlockDiag j (A * B) := by
    intro A B hA hB a b hab
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : (a : ℕ) < N - j ↔ (c : ℕ) < N - j
    · rw [hB c b (fun hcb => hab (hc.trans hcb)), mul_zero]
    · rw [hA a c hc, zero_mul]
  refine mul (mul (fun a b hab => ?_) hG) hh
  rw [Matrix.conjTranspose_apply, hh b a (fun e => hab e.symm), star_zero]
end GlobalTheory.CompanionTheory.Ar.PB.StepBlock
