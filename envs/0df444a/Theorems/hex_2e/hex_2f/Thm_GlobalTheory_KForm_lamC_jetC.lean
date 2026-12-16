-- Prove2me | Theorems.hex_2e.hex_2f.Thm_GlobalTheory_KForm_lamC_jetC
-- name    : GlobalTheory.KForm.lamC_jetC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:34:11.805133+00:00
-- url     : https://prove2.me/theorems/2e2ff43d-c8a1-524d-a2ea-6de906f1948a
-- title:
--   KForm: lam C jet C
-- statement:
--   The KForm construction uses the lam C jet C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelEntriesFormTrueChains.lean#L158-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KernelEntriesFormTrueChains.lean#L158-L203

import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_02.hex_4c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ThetaIsometryFactsHold
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Mathlib
import Definitions.hex_98.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductPairingDeterminedByCanonicalMapStatement
import Definitions.hex_f8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetMapFrameEqApplyQAdaptedCoordinatesStatement
import Definitions.hex_3e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetMapIdentityTransportComplexToPadicStatement
import Definitions.hex_e5.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SupportDegreeEqOfMemWeightPolynomialsStatement
import Definitions.hex_93.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelFormComplexPolynomialIdentityStatement
import Definitions.hex_78.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueKernelJetsLiftDegreesAlgebraicStatement
import Definitions.hex_a3.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DtTiedTrue
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_e0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelDetAdelicOfPinned
import Definitions.hex_96.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChainsSatisfyConditions
import Definitions.hex_41.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RhoThreeOfOfDeterminantCharacterFiniteOrderType
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_57.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelCharactersEqReference
import Definitions.hex_20.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelEntriesFormTrueChains
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_83.hex_e3.Thm_GlobalTheory_XiTopCoef_TopTerm_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.KForm
open Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric

theorem GlobalTheory.KForm.lamC_jetC (D : D7) {N N' p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (cD : D.what₂.Tau → ℂ) (hc : ∀ τ, cD τ ∈ Qbar)
    (G : VC D N N' → ℂ) (m : DVar D.what₂.Tau N N' →₀ ℕ) (hm : jetC cD G m ∈ Qbar) :
    lamC lam (jetC cD G m) = (m.prod fun k n => lamC lam (cD k.1) ^ n) * (m.prod fun _ n => (n.factorial : ℂ_[p])) *
      lamC lam (Formalism.MainNotions.TaylorLogMetric.taylor D G m) := by sorry
