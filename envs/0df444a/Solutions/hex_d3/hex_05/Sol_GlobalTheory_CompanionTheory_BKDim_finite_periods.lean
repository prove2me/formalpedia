-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BKDim.finite_periods
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:44:59.818205+00:00
-- url     : https://prove2.me/submissions/9d5be82c-abfe-48f9-a56a-402500879c3d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComponentEquiv
import Definitions.hex_b3.hex_92.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LinearRelationExactSequenceDimStatement
import Definitions.hex_f8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TmulOneMemDcris
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_26.hex_d7.Thm_GlobalTheory_BKRightExact_Dcris_res
import Theorems.hex_72.hex_7a.Thm_GlobalTheory_BKRightExact_DdR_res
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_a1.hex_e2.Thm_GlobalTheory_T_concretePeriod_deRham_module_finrank_le
import Theorems.hex_db.hex_42.Thm_GlobalTheory_T_fontaine_inequality_dcris_finite_concrete_rings


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKDim
namespace GlobalTheory.CompanionTheory.BKDim
theorem _root_.solution {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI)
    (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [FiniteDimensional ℚ_[l] LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
    [FiniteDimensional LL V] (ρ : Representation LL ↥(GK K) V) :
    FiniteDimensional LL ↥(Dcris (P.PD K) ρ) ∧ FiniteDimensional LL ↥(DdR (P.PD K) ρ) := by
  let L : FinExt l := ⟨⊥, inferInstance⟩
  letI : Algebra ↥L.1 LL :=
    ((algebraMap ℚ_[l] LL).comp (IntermediateField.botEquiv ℚ_[l] (Om l)).toRingEquiv.toRingHom).toAlgebra
  haveI : IsScalarTower ℚ_[l] ↥L.1 LL := IsScalarTower.of_algebraMap_eq fun x =>
    (congrArg (algebraMap ℚ_[l] LL) ((IntermediateField.botEquiv ℚ_[l] (Om l)).commutes x)).symm
  haveI : FiniteDimensional ↥L.1 LL := Module.Finite.of_restrictScalars_finite ℚ_[l] _ _
  letI : Module ↥L.1 V := Module.compHom V (algebraMap ↥L.1 LL)
  haveI : IsScalarTower ↥L.1 LL V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower ℚ_[l] ↥L.1 V := IsScalarTower.to₁₂₄ ℚ_[l] ↥L.1 LL V
  haveI : FiniteDimensional ↥L.1 V := Module.Finite.trans LL V
  have h1 := (GlobalTheory.T.fontaine_inequality_dcris_finite_concrete_rings l P AI T K L).2 V (GlobalTheory.BKRightExact.res ↥L.1 ρ)
  have h2 := (GlobalTheory.T.concretePeriod_deRham_module_finrank_le l P AI T K L V (GlobalTheory.BKRightExact.res ↥L.1 ρ)).1
  rw [GlobalTheory.BKRightExact.Dcris_res] at h1
  rw [GlobalTheory.BKRightExact.DdR_res] at h2
  have h1' : Module.Finite ↥L.1 ↥(Dcris (P.PD K) ρ) := h1
  have h2' : Module.Finite ↥L.1 ↥(DdR (P.PD K) ρ) := h2
  exact ⟨Module.Finite.of_restrictScalars_finite ↥L.1 LL _,
    Module.Finite.of_restrictScalars_finite ↥L.1 LL _⟩
end GlobalTheory.CompanionTheory.BKDim
