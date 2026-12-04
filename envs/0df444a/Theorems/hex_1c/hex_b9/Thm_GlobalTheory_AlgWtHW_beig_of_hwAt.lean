-- Prove2me | Theorems.hex_1c.hex_b9.Thm_GlobalTheory_AlgWtHW_beig_of_hwAt
-- name    : GlobalTheory.AlgWtHW.beig_of_hwAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:49:08.417125+00:00
-- url     : https://prove2.me/theorems/1cb98fe8-058e-5ab4-b1f8-8be8a48887a6
-- title:
--   Alg Wt HW: beig of hw At
-- statement:
--   The Alg Wt HW construction uses the beig of hw At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgWeightHighestWeightExistsUniqueAntitone.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgWeightHighestWeightExistsUniqueAntitone.lean#L76-L81

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolynomialRepGLComplexAlgebraicWeightEvalPointStatement
import Definitions.hex_84.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicWeightSpanTranslatesFactorCommutantStatement
import Definitions.hex_0b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominanceOrderLEOfMemSpanWeightVectorsDominatedBStatement
import Definitions.hex_3d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemSpanLowerWeightsOfBorelEigenvectorStatement
import Definitions.hex_ee.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTorusWeightOfPolyRepCompSwapStatement
import Definitions.hex_b5.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBorelEigenvectorOfPolynomialRepGLComplexStatement
import Definitions.hex_f6.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicWeightPolyMatrixChangeOfBasisStatement
import Definitions.hex_47.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightHighestWeightExistsUniqueAntitone
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.AlgWtHW
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField Finset
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem GlobalTheory.AlgWtHW.beig_of_hwAt {a : AlgWt L n} {τ : L →+* ℂ} {lam : Fin n → ℤ} (h : a.HWAt τ lam) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b : Module.Basis ι ℂ a.W)
      (P : ι → ι → MvPolynomial ((L →+* ℂ) × Fin n × Fin n) ℂ) (v : ι → ℂ),
      Agrees a b P ∧ IsBEig (fun B => evM P (evPt τ B)) v lam := by sorry
