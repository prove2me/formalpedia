-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.exists_not_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:56:12.077201+00:00
-- url     : https://prove2.me/submissions/e3a349dd-bb68-4150-b78e-bd56fc1a7c19

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_f2.hex_68.Thm_GlobalTheory_CompanionTheory_RatioBase_ge_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} (s : Fv F v) : ∃ N : ℕ, ∀ i, N < i → ¬ Ge v i s := by
  by_cases hs : s = 0
  · exact ⟨0, fun i _ h => h.1 hs⟩
  have h0 : Valued.v s ≠ 0 := (Valued.v : Valuation (Fv F v) _).ne_zero_iff.2 hs
  refine ⟨(-(Valued.v s).log).toNat, fun i hi h => ?_⟩
  have h2 := ((ge_iff v i s).1 h).2
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp] at h2
  have := Int.self_le_toNat (-(Valued.v s).log)
  omega
end GlobalTheory.CompanionTheory.RatioBase
