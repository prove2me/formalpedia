-- Prove2me | solution 1 for GlobalTheory.FlatLine.mem_iff_of_valuation_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:40:22.816664+00:00
-- url     : https://prove2.me/submissions/ac2a159d-869e-4618-ada6-10eeeca46609

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_94.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationWeightedLogNormSum
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingSumDegreeFormula
import Definitions.hex_5b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLineDegreeInvariantFiniteExtension
import Theorems.hex_57.hex_d0.Thm_GlobalTheory_FlatLine_exp_ne_zero_of_valuation_pow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module GlobalTheory.FlatLine Formalism.BasicNotions
open GlobalTheory GlobalTheory.FlatLine
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']
namespace GlobalTheory.FlatLine
theorem _root_.solution {π : HeightOneSpectrum (𝓞 k') → HeightOneSpectrum (𝓞 k)}
    {ε : HeightOneSpectrum (𝓞 k') → ℕ}
    (hv : ∀ 𝔓 (z : k), 𝔓.valuation k' (algebraMap k k' z) = (π 𝔓).valuation k z ^ ε 𝔓)
    (𝔓 : HeightOneSpectrum (𝓞 k')) (x : 𝓞 k) :
    x ∈ (π 𝔓).asIdeal ↔ 𝔓.valuation k' (algebraMap k k' (x : k)) < 1 := by
  rw [hv, pow_lt_one_iff (exp_ne_zero_of_valuation_pow hv 𝔓), ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := k)]
end GlobalTheory.FlatLine
