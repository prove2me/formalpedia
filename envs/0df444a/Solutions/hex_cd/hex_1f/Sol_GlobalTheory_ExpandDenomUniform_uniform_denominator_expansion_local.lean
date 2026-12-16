-- Prove2me | solution 1 for GlobalTheory.ExpandDenomUniform.uniform_denominator_expansion_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:41:14.533323+00:00
-- url     : https://prove2.me/submissions/c9ba62e8-f1da-4c7c-8654-60aea3bc08f2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticPairRankOneTraceStatement
import Definitions.hex_94.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterKernelIntegralTraceStatement
import Definitions.hex_09.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDualLatticeDenominatorStatement
import Definitions.hex_e6.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelRankOneBoundedDenominatorStatement
import Definitions.hex_4c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatCongruenceLevelStatement
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedFiniteMapsRestriction
import Definitions.hex_3e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedHermitianModelsEigenExists
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_29.hex_45.Thm_GlobalTheory_T_schwartz_bruhat_congruence_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ExpandDenomUniform
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ExpandDenomUniform
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ) {κ : Type} [Fintype κ]
    (g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ) (hg : g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ (f : (κ → mixedEmbedding.mixedSpace F) → ℂ) (a b : κ → AF F),
      (∀ k, evI F (a k) = 0 ∧ evI F (b k) = 0 ∧
        (∀ v, ∃ c ∈ v.adicCompletionIntegers F, evFin F v (a k) = (M₀ : Fv F v) * c) ∧
        (∀ v, ∃ c ∈ v.adicCompletionIntegers F, evFin F v (b k) = (M₀ : Fv F v) * c)) →
      schr ψ (a, b) (pureA F f g) = pureA F f g :=
  GlobalTheory.T.schwartz_bruhat_congruence_level ψ hψ g hg
end GlobalTheory.ExpandDenomUniform
