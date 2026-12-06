-- Prove2me | solution 1 for GlobalTheory.MtInHecke.localized_eq_of_commensurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:40:38.332283+00:00
-- url     : https://prove2.me/submissions/acd09e3a-506a-4615-a426-09b036c03c4a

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
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_5b.hex_97.Thm_Formalism_L2_DIV_lc_mul_notMem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open Formalism.L2.Col Formalism.HermitianLatticesTheory Module
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.MtInHecke
theorem _root_.solution {W : Type} [AddCommGroup W] [Module (𝓞 K) W] (w : HeightOneSpectrum (𝓞 K))
    {M M' : Submodule (𝓞 K) W} {s : 𝓞 K} (hs : s ∉ w.asIdeal) (h1 : ∀ x ∈ M, s • x ∈ M') (h2 : ∀ x ∈ M', s • x ∈ M) :
    Formalism.HermitianLatticesTheory.localization₂ w.asIdeal M = Formalism.HermitianLatticesTheory.localization₂ w.asIdeal M' := by
  apply le_antisymm
  · rintro x ⟨t, ht, hx⟩
    exact ⟨s * t, lc_mul_notMem w hs ht, by rw [mul_smul]; exact h1 _ hx⟩
  · rintro x ⟨t, ht, hx⟩
    exact ⟨s * t, lc_mul_notMem w hs ht, by rw [mul_smul]; exact h2 _ hx⟩
end GlobalTheory.MtInHecke
