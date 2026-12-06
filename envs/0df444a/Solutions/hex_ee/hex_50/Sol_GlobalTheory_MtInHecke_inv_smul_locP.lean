-- Prove2me | solution 1 for GlobalTheory.MtInHecke.inv_smul_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:43:17.083396+00:00
-- url     : https://prove2.me/submissions/24f5fc4c-2bef-4a1c-a889-aac29fab2d8d

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtLvlFormMemCutSp
import Definitions.hex_da.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TranslatedStdLatticeLatticeComparisonRational
import Definitions.hex_fa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelSubgroupBoundedOpenHyperspecialStatement
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRationalGLOfUnitaryGroupGramUnitGram
import Definitions.hex_f3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeExpNegOneOfLtOne
import Definitions.hex_61.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLevelFormsIffStdGroupTypeSpaceStatement
import Definitions.hex_9a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicFormFunctionValuesMemCoefficientLatticeStatement
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorKeepsRationalIntegralLevelForms
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MtInHecke
namespace GlobalTheory.MtInHecke
theorem _root_.solution {K U : Type} [Field K] [NumberField K] [AddCommGroup U] [Module K U] [Module (𝓞 K) U]
    [IsScalarTower (𝓞 K) K U] (w : HeightOneSpectrum (𝓞 K)) (M : Submodule (𝓞 K) U) {q : ℕ} (N : ℕ)
    (hq : (q : 𝓞 K) ∉ w.asIdeal) {v : U} (hv : v ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal M) :
    ∃ t : 𝓞 K, t ∉ w.asIdeal ∧ t • (((q : K) ^ N)⁻¹ • v) ∈ M := by
  obtain ⟨t, ht, hv⟩ := hv
  have hq0 : (q : K) ≠ 0 := by
    intro h
    have : q = 0 := by exact_mod_cast h
    apply hq
    rw [this, Nat.cast_zero]
    exact w.asIdeal.zero_mem
  refine ⟨t * (q : 𝓞 K) ^ N, fun h => ?_, ?_⟩
  · rcases w.isPrime.mem_or_mem h with h | h
    · exact ht h
    · exact hq (w.isPrime.mem_of_pow_mem _ h)
  · rw [mul_smul, ← algebraMap_smul K ((q : 𝓞 K) ^ N), map_pow, map_natCast, smul_smul ((q : K) ^ N),
      mul_inv_cancel₀ (pow_ne_zero _ hq0), one_smul]
    exact hv
end GlobalTheory.MtInHecke
