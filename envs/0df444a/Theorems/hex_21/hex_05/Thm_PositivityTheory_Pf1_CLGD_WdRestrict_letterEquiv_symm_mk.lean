-- Prove2me | Theorems.hex_21.hex_05.Thm_PositivityTheory_Pf1_CLGD_WdRestrict_letterEquiv_symm_mk
-- name    : PositivityTheory.Pf1.CLGD.WdRestrict.letterEquiv_symm_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:17:08.885853+00:00
-- url     : https://prove2.me/theorems/2105296c-658c-54d5-bae8-c1040930df04
-- title:
--   Wd Restrict: letter Equiv symm mk
-- statement:
--   The Wd Restrict construction uses the letter Equiv symm mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/WdRestrict.lean#L305-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/WdRestrict.lean#L305-L306

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_16.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_WdRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open scoped Pointwise Topology
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.WdRestrict
variable {LL U D₁ D₂ : Type} [Field LL] [Field U] [AddCommGroup D₁] [Module LL D₁] [AddCommGroup D₂] [Module LL D₂]
  (m₁ : U →+* End LL D₁) (m₂ : U →+* End LL D₂) (F : Type) [Field F] [Algebra LL F] (τ : U →+* F)

theorem PositivityTheory.Pf1.CLGD.WdRestrict.letterEquiv_symm_mk (T : D₁ ≃ₗ[LL] D₂) (hT : ∀ c x, T (m₁ c x) = m₂ c (T x)) (x : D₂) :
    (letterEquiv m₁ m₂ F τ T hT).symm (letterMk m₂ F τ x) = letterMk m₁ F τ (T.symm x) := by sorry

attribute [defeq] PositivityTheory.Pf1.CLGD.WdRestrict.letterEquiv_symm_mk
