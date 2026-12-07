-- Prove2me | solution 1 for GlobalTheory.GoodPlaces.eventually_coeffs_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:53:05.247126+00:00
-- url     : https://prove2.me/submissions/a07ff2fc-7110-4d15-8987-7d3e8e152dba

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_00.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_2f.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AevalRootEqZeroIff
import Definitions.hex_89.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_SeparableIntegralModelAlmostAll
import Theorems.hex_ed.hex_68.Thm_GlobalTheory_GoodPlaces_eventually_valued_le_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_35.hex_3a.Thm_GlobalTheory_UTr_IsCyc_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GoodPlaces
namespace GlobalTheory.GoodPlaces
theorem _root_.solution {E : Type} [Field E] [NumberField E] (P : E[X]) :
    ∀ᶠ w in Filter.cofinite (α := HeightOneSpectrum (𝓞 E)),
      ((P.map (algebraMap E (w.adicCompletion E))).coeffs : Set (w.adicCompletion E)) ⊆
        intL (w.adicCompletion E) := by
  have hall : ∀ᶠ w in Filter.cofinite (α := HeightOneSpectrum (𝓞 E)),
      ∀ n ∈ P.support, Valued.v (algebraMap E (w.adicCompletion E) (P.coeff n)) ≤ 1 :=
    (Filter.eventually_all_finset P.support).2 fun n _ => eventually_valued_le_one (P.coeff n)
  filter_upwards [hall] with w hw
  intro c hc
  rw [Finset.mem_coe, Polynomial.mem_coeffs_iff] at hc
  obtain ⟨n, -, rfl⟩ := hc
  rw [Polynomial.coeff_map]
  change Valued.v (algebraMap E (w.adicCompletion E) (P.coeff n)) ≤ 1
  by_cases h0 : P.coeff n = 0
  · rw [h0, map_zero, map_zero]
    exact zero_le'
  · exact hw n (Polynomial.mem_support_iff.2 h0)
end GlobalTheory.GoodPlaces
