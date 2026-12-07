-- Prove2me | Theorems.hex_00.hex_02.Thm_GlobalTheory_PolDense_exists_complex_structure_pair
-- name    : GlobalTheory.PolDense.exists_complex_structure_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:20:45.776543+00:00
-- url     : https://prove2.me/theorems/00025b03-7d31-5f87-85fc-9dd641fcc21b
-- title:
--   Pol Dense: exists complex structure pair
-- statement:
--   The Pol Dense construction uses the exists complex structure pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialFockDenseGood.lean#L25-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialFockDenseGood.lean#L25-L89

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_69.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsComplexStructureGaussVacuumFockEquations
import Definitions.hex_b4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTriplePolynomialFockStableMulTraceLinear
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TracePairingArchimedeanVarsNondegenerateRight
import Definitions.hex_38.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuaSmoothFamilyComplexGaussiansStatement
import Definitions.hex_51.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroGaussianVectorStatement
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_9e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatibleStatement
import Definitions.hex_6d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSubmoduleEqTopOfGaussianMemDerivStableStatement
import Definitions.hex_fc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockDenseGood
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.PolDense
open GlobalTheory.GaussFockJ GlobalTheory.ThK.EvAt0.PolD

theorem GlobalTheory.PolDense.exists_complex_structure_pair {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (B : Base F E) {n d : ℕ} (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) {r s r' s' : ℕ}
    (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (hW : W.IsSkew σ B r' s') (f₀ : SInf F (Fin n × Fin d))
    (hG : M.IsGauss B.ψ B.emb f₀) :
    ∃ J₀ : ((Fin n × Fin d → mixedEmbedding.mixedSpace F) × (Fin n × Fin d → mixedEmbedding.mixedSpace F)) →ₗ[ℝ]
        ((Fin n × Fin d → mixedEmbedding.mixedSpace F) × (Fin n × Fin d → mixedEmbedding.mixedSpace F)),
      (∀ w, J₀ (J₀ w) = -w) ∧ ∀ w x, GlobalTheory.GaussLine.dHeis (GlobalTheory.GaussLine.pairInf F (Fin n × Fin d)) (J₀ w) ⇑f₀ x =
        Complex.I * GlobalTheory.GaussLine.dHeis (GlobalTheory.GaussLine.pairInf F (Fin n × Fin d)) w ⇑f₀ x := by sorry
