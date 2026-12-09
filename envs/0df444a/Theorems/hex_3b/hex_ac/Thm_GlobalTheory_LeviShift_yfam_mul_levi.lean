-- Prove2me | Theorems.hex_3b.hex_ac.Thm_GlobalTheory_LeviShift_yfam_mul_levi
-- name    : GlobalTheory.LeviShift.yfam_mul_levi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T06:03:52.564034+00:00
-- url     : https://prove2.me/theorems/3baceb1c-595d-5686-8e87-640bfd964595
-- title:
--   Levi Shift: yfam mul levi
-- statement:
--   The Levi Shift construction uses the yfam mul levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TruncationFamilyLeviShift.lean#L83-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TruncationFamilyLeviShift.lean#L83-L111

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_d6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsAUnit
import Definitions.hex_74.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviMonotoneInParabolicStatement
import Definitions.hex_2d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaDecompositionAdelicStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicDeterminantMultiplicativeStatement
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModulusCharacterProductEqAbsDetStatement
import Definitions.hex_c8.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelParabolicDeterminantAbsOneStatement
import Definitions.hex_ec.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylConjugateParabolicLogModulusStatement
import Definitions.hex_7c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviLogModulusVectorStatement
import Definitions.hex_f3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationFamilyLeviShift
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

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
open GlobalTheory.LeviShift
noncomputable section
open GlobalTheory GlobalTheory.LeviShift

theorem GlobalTheory.LeviShift.yfam_mul_levi : ∀ (D : D7) (V : HSp D) (Φ : WittFrame V) (L : _) (a : _), Φ.IsGood D.sp.cm L a → ∀ P, IsPar P → ∀ m ∈ Φ.levi D.sp.cm (AF D.host.F) P, ∃ h : A0 (wittIndex V), ∀ Q ∈ parP (aP P) ∅, ∀ x Tr, Yfam Φ (levelAll D.sp.cm.sig V.gram L a) (m * x) Tr Q = Yfam Φ (levelAll D.sp.cm.sig V.gram L a) x Tr Q + pr Q h := by sorry
