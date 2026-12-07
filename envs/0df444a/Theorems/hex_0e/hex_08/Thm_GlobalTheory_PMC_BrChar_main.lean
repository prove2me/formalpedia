-- Prove2me | Theorems.hex_0e.hex_08.Thm_GlobalTheory_PMC_BrChar_main
-- name    : GlobalTheory.PMC.BrChar.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:48:05.035867+00:00
-- url     : https://prove2.me/theorems/0e08894b-f72a-5558-9bd0-30df905d8f7b
-- title:
--   Br Char: main
-- statement:
--   The Br Char construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapAlgebraMap.lean#L43-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapAlgebraMap.lean#L43-L137

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_LTCrys
import Definitions.hex_25.hex_41.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EqNegOneOfJumpAt
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramified
import Definitions.hex_47.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateEndomorphismUnique
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLeOneOfLt
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapAlgebraMap
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_00.hex_47.Thm_Formalism_KernelCokernelLengths_KernelCokernelEqualityLemmas_main
import Theorems.hex_b8.hex_9b.Thm_Formalism_KernelCokernelLengths_KernelCokernelLemmas_main
import Theorems.hex_d5.hex_eb.Thm_Formalism_KernelCokernelLengths_LengthSplittingLemmas_main
import Theorems.hex_4a.hex_c5.Thm_Formalism_LIFT_CocyclePolynomialSubmodules_main
import Theorems.hex_c2.hex_07.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_main
import Theorems.hex_14.hex_71.Thm_GlobalTheory_AcrisK_main
import Theorems.hex_48.hex_ec.Thm_GlobalTheory_AinfK_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_DeRhamSplit_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_a5.hex_80.Thm_GlobalTheory_DiscUniformisation_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_e5.hex_81.Thm_GlobalTheory_InertiaLift_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_69.hex_8e.Thm_GlobalTheory_LTLog_main
import Theorems.hex_74.hex_83.Thm_GlobalTheory_LTTateC_main
import Theorems.hex_71.hex_48.Thm_GlobalTheory_LTTilt_main
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.LocLanglands GlobalTheory.WeilDeligne TensorProduct CompanionTheory.PRW.ACWD GlobalTheory.PZ GlobalTheory.PMC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.PMC GlobalTheory.PMC.BrChar

theorem GlobalTheory.PMC.BrChar.main : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime]
    (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O),
    GlobalTheory.Pst.Induces Bw → ∀ (a : Weil h →* (w.adicCompletion E)ˣ), IsLocalArtin h a →
    ∀ (π : (w.adicCompletion E)ˣ), IsUnifAt w π →
    ∀ (j₀ : {j : w.adicCompletion E →+* Qbar l // Continuous j}) (LL : FinExt l)
      (ψ : ↥(Dec (F := E) A) →* GL (Fin 1) ↥LL.1), Continuous (ent ψ) →
      (∀ σ : Weil h, ent ψ ⟨σ, Weil_le_Dec h σ.2⟩ = j₀.1 (((a σ : (w.adicCompletion E)ˣ) : w.adicCompletion E) * ((π : w.adicCompletion E) ^ deg σ))) →
      ∃ (τ₀ : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥LL.1) (χ : ↥(GK Bw.Kw) →* (↥Bw.Kw.1)ˣ) (π' : ↥(OL Bw.Kw)) (z : ℕ → Om l),
        (∀ x : E, j₀.1 (algebraMap E (w.adicCompletion E) x) = ((τ₀ ⟨Bw.j (algebraMap E Ω x), Bw.j_E x⟩ : ↥LL.1) : Qbar l)) ∧
        LTData Bw.Kw χ π' z ∧ ((τ₀ (π' : ↥Bw.Kw.1) : ↥LL.1) : Qbar l) = j₀.1 (π : w.adicCompletion E) ∧
        ∀ g : ↥(Dec (F := E) A), ent ψ g = ((τ₀ ((χ (Bw.e g) : (↥Bw.Kw.1)ˣ) : ↥Bw.Kw.1) : ↥LL.1) : Qbar l) := by sorry
