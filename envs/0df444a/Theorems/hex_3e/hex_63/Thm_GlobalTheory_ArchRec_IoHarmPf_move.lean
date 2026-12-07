-- Prove2me | Theorems.hex_3e.hex_63.Thm_GlobalTheory_ArchRec_IoHarmPf_move
-- name    : GlobalTheory.ArchRec.IoHarmPf.move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:15:45.47915+00:00
-- url     : https://prove2.me/theorems/3e632821-9cbb-5b21-becb-a80a25edebeb
-- title:
--   Io Harm Pf: move
-- statement:
--   The Io Harm Pf construction uses the move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestKTypeFockMapHarmonicOfDiscreteSeries.lean#L276-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowestKTypeFockMapHarmonicOfDiscreteSeries.lean#L276-L296

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_1f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTraceStatement
import Definitions.hex_c7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilMaximalCompactFockSubstitutionCharacterStatement
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_fe.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MixedLaplacianKillsProductOfMinors
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDiscreteSeriesLowestKTypeSmoothIrredu
import Definitions.hex_9c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeSmoothModelsOnThetaTargets
import Definitions.hex_cc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorsInjectiveNonzeroVacuum
import Definitions.hex_cb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeCoefficientWeightEqMinorWeights
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_db.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeValuesKilledByLoweringPart
import Definitions.hex_b6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtYAndItYOfPair
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_30.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtEqInfMat
import Definitions.hex_ae.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFockMapHarmonicOfDiscreteSeries
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.IoHarmPf
open GlobalTheory.Mem.RealTranslate GlobalTheory.Mem.AutSpace GlobalTheory.PointAtPlaceHom
open scoped ComplexOrder
open Formalism.MainNotions.StandardLattice (infMat)
variable {D : D7} {V W : HSp D} {S' : D.what₂.Tau → SPar} (M' : DSModel W S') {ψ : AddChar (AF D.host.F) ℂ}
  {θ : InfFam D} {χS χT : (AE D)ˣ →* Circle} {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
  {pt : PolF D W.rank V.rank →ₗ[ℂ] (WO V W → ℂ)}

theorem GlobalTheory.ArchRec.IoHarmPf.move (hθ : IsInfFam θ) (hω : IsWeilDatumO ψ V W χS χT ω) (hpt : ∀ P, IsThetaFunO ψ V W (pt P))
    {τ : D.what₂.Tau} {d : ℕ} (g : GA D V × GA D W) (S : PolF D W.rank V.rank → PolF D W.rank V.rank)
    (hS : ∀ e Q, Q.IsHomogeneous e → (S Q).IsHomogeneous e) (hg : ∀ Q, ω g (pt Q) = pt (S Q))
    {X X' : Matrix (Fin W.rank) (Fin W.rank) ℂ} (hX' : X' ∈ lieAt W τ) (hc' : cart M' τ * X' = -(X' * cart M' τ))
    (hcomm : ∀ t : ℝ, ((1 : GA D V), oneP θ W τ X t) * g = g * (1, oneP θ W τ X' t))
    {P : PolF D W.rank V.rank} (hP : IsHarm M' τ (actTgt θ ω τ) pt d P) :
    ∃ P', PolDer (actTgt θ ω τ) pt X (S P) P' ∧ P'.IsHomogeneous (d + 2) := by sorry
