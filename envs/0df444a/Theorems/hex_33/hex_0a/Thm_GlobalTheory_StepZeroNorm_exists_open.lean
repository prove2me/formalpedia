-- Prove2me | Theorems.hex_33.hex_0a.Thm_GlobalTheory_StepZeroNorm_exists_open
-- name    : GlobalTheory.StepZeroNorm.exists_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:17:11.295615+00:00
-- url     : https://prove2.me/theorems/330a6609-e878-5b2b-84fb-b3f916007ef7
-- title:
--   Step Zero Norm: exists open
-- statement:
--   The Step Zero Norm construction uses the exists open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PeterssonStepZeroScalarFormsEqPosMulInner.lean#L87-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PeterssonStepZeroScalarFormsEqPosMulInner.lean#L87-L115

import Mathlib
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_97.hex_73.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairForm
import Definitions.hex_72.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnitRatio
import Definitions.hex_59.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitOfUnitary
import Definitions.hex_4b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralDefiniteQuotientEqClassSumStatement
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousFinGL
import Definitions.hex_46.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryClassRepresentativesBijective
import Definitions.hex_30.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousPhiPrV
import Definitions.hex_57.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsTransportAdelicCorrection
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_c1.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelADef
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_26.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeterssonStepZeroScalarFormsEqPosMulInner
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StepZeroNorm
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.StepZeroNorm.exists_open {D : D7} (V : HSp D) {n : ℕ} (hn : V.rank = n) {J : Matrix (Fin n) (Fin n) D.host.E}
    (hJ : J = V.gram.reindex (finCongr hn) (finCongr hn)) {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
    {S : StepLevel D.host.F D.host.E (sigD D) J T f bad} {G : GLoc D.host.F D.host.E (sigD D) D.host.g} {a t nb skip fc : ℕ} {zl : Bool}
    (L : GLev S G a t nb skip fc zl) :
    ∃ W : Subgroup (GA D V), IsOpen (W : Set (GA D V)) ∧ ∀ k ∈ W, k ∈ GfC V → ∀ κ : S.U, κ.1.1 = finM V hn k → S.chi κ = 1 := by sorry
