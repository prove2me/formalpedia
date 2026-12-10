-- Prove2me | Theorems.hex_06.hex_55.Thm_GlobalTheory_TopStepPrimes_redGL_eq_one_of_lqPrinc
-- name    : GlobalTheory.TopStepPrimes.redGL_eq_one_of_lqPrinc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:34:18.320024+00:00
-- url     : https://prove2.me/theorems/06559e22-dad6-5ab7-b21e-4e4462a9355d
-- title:
--   Top Step Primes: red GL eq one of lq Princ
-- statement:
--   The Top Step Primes construction uses the red GL eq one of lq Princ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RedGLEqOneOfLqPrinc.lean#L42-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RedGLEqOneOfLqPrinc.lean#L42-L65

import Mathlib
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_42.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegralFundamentalDomainEqSumDoubleCoset
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_ba.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartFromAdelicDictionary
import Definitions.hex_ff.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFramedLevelIffTwoAdelicPoints
import Definitions.hex_0a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedPointClassesBijectiveDoubleCosets
import Definitions.hex_de.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StabIffMemConj
import Definitions.hex_90.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsK1PointCongruent
import Definitions.hex_db.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedGLEqOneOfLqPrinc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open Formalism.L2.Theta GlobalTheory.Mem.Th Filter Topology MeasureTheory
open GlobalTheory.Mem.ColAd GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2.TC
open Formalism.MainNotions Formalism.L2.Ker Formalism.UG GlobalTheory.Mem.Col2.TopCh
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TopStepPrimes
open IsDedekindDomain.HeightOneSpectrum GlobalTheory.TopStep

theorem GlobalTheory.TopStepPrimes.redGL_eq_one_of_lqPrinc {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
    (g : GLint E n P) (hg : lqPrinc P 1 (g : Sp E n ≃ₗ[E] Sp E n)) : redGL n P g = 1 := by sorry
