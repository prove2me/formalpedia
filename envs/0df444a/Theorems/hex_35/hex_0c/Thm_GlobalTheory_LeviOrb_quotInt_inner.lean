-- Prove2me | Theorems.hex_35.hex_0c.Thm_GlobalTheory_LeviOrb_quotInt_inner
-- name    : GlobalTheory.LeviOrb.quotInt_inner
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:08:55.576675+00:00
-- url     : https://prove2.me/theorems/350cb164-236a-5ac9-82d3-6016b336bbc0
-- title:
--   Levi Orb: quot Int inner
-- statement:
--   The Levi Orb construction uses the quot Int inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticTraceFromModel.lean#L163-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticTraceFromModel.lean#L163-L202

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Definitions.hex_f9.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralizerRegularLeviCommutativeNoncompactStatement
import Definitions.hex_3c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibrationStatement
import Definitions.hex_a1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeHypothesisFormsAgreeStatement
import Definitions.hex_74.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviMonotoneInParabolicStatement
import Definitions.hex_6c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationCoefficientsInvariantStatement
import Definitions.hex_56.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularCentralizerNoncompactStatement
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleTestVanishingStatement
import Definitions.hex_14.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingProjectionStatement
import Definitions.hex_48.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticTraceFromModel
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_6d.hex_0e.Thm_GlobalTheory_IwSplitFrame_ff
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open GlobalTheory GlobalTheory.LeviOrb
variable {D : D7} {V : HSp D}

theorem GlobalTheory.LeviOrb.quotInt_inner (hTC : GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic.TypeConstTermVanish) (T : TypeDataG V) (U : AuxiliaryPlaceHermitianSpace V)
    (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)) (fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ)
    (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ)
    (hF : IsTestFin T U μf ff) (hμ : ∀ v, (μf v).IsHaarMeasure)
    (hH : GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors.HypH (k := fun v : T.S => ResF v.1) T.τ) (Φ : WittFrame V) (P : Finset (SV (wittIndex V)))
    (hP : IsPar P) (γ : GF V) (hγ : IsRegSS γ.1.1) (hγP : rat V γ ∈ Φ.levi D.sp.cm (AF D.host.F) P)
    (hle : cent (rat V γ) ≤ Φ.levi D.sp.cm (AF D.host.F) P)
    (C Dd : Finset (SV (wittIndex V)) → GAd D.sp.cm.sig V.gram → ℂ)
    (hC : ∀ Q ∈ parF (aP P) ∅, Continuous (C Q) ∧ (∀ m ∈ Φ.levi D.sp.cm (AF D.host.F) P, ∀ y, C Q (m * y) = C Q y) ∧
      ∀ u ∈ Q, ∀ hW : GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.IsIsotropic V (Φ.sub u), ∀ n ∈ NA (IsoFlag.single hW), ∀ y, C Q (n * y) = C Q y)
    (hD1 : ∀ z, Dd ∅ z = 1) (wf : GAd D.sp.cm.sig V.gram → ℂ)
    (hsplit : ∀ y ∈ atPts D.sp.cm.sig V.gram T.S, ∀ z ∈ awayPts D.sp.cm.sig V.gram T.S,
      wf (y * z) = ∑ Q ∈ parF (aP P) ∅, C Q y * Dd Q z)
    (bb : awayPts D.sp.cm.sig V.gram T.S)
    (dg : Measure (∀ v : T.S, GLoc D.sp.cm.sig V.gram v)) [dg.IsHaarMeasure]
    (dt : Measure (cent (projAt D.sp.cm.sig V.gram T.S (rat V γ)))) [dt.IsHaarMeasure] :
    quotInt (cent (projAt D.sp.cm.sig V.gram T.S (rat V γ))) dt dg (fun x =>
      wf (embAt D.sp.cm.sig V.gram T.S x * bb) *
          conjFn (rat V γ) (tensor D.sp.cm.sig V.gram fa ff) (embAt D.sp.cm.sig V.gram T.S x * bb) -
        C ∅ (embAt D.sp.cm.sig V.gram T.S (projAt D.sp.cm.sig V.gram T.S (embAt D.sp.cm.sig V.gram T.S x * bb))) *
          conjFn (rat V γ) (tensor D.sp.cm.sig V.gram fa ff) (embAt D.sp.cm.sig V.gram T.S x * bb)) = 0 := by sorry
