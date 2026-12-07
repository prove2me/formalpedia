-- Prove2me | Theorems.hex_1d.hex_f7.Thm_GlobalTheory_T_local_norm_of_valuation_profile
-- name    : GlobalTheory.T.local_norm_of_valuation_profile
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:16:52.282789+00:00
-- url     : https://prove2.me/theorems/1df7f571-d106-5764-ac2b-fcef0bea1274
-- title:
--   T: local norm of valuation profile
-- statement:
--   The T construction uses the local norm of valuation profile property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOfValuationProfileStatement.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalNormOfValuationProfileStatement.lean#L20-L27

import Mathlib
import Definitions.hex_e6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOfValuationProfile
import Mathlib
import Definitions.hex_ff.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariant
import Definitions.hex_c4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_5b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOfValuationProfileStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open IsDedekindDomain
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_norm_of_valuation_profile : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (L : Submodule (𝓞 E) (Fin n → E)) (v : HeightOneSpectrum (𝓞 F)) (y : Fin n → Fv F v ⊗[F] E)
    (e : HeightOneSpectrum (𝓞 E) → ℤ),
    (∀ c : Fv F v ⊗[F] E, c • y ∈ latLoc F L v ↔
        ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v → GlobalTheory.UnrTate.valAt v w c ≤ WithZero.exp (-e w)) →
      (GlobalTheory.EisMidHt.normFin F L v y : ℝ) =
        ∏ w ∈ Formalism.L2.Host.aboveF (L := E) F v, (Ideal.absNorm w.asIdeal : ℝ) ^ e w := by sorry
