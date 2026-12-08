-- Prove2me | Theorems.hex_44.hex_a8.Thm_GlobalTheory_LeviShift_inner_vector_inverse_levi_shift
-- name    : GlobalTheory.LeviShift.inner_vector_inverse_levi_shift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T06:05:03.300092+00:00
-- url     : https://prove2.me/theorems/44a8abaa-fb24-5754-89e1-af7d74e23224
-- title:
--   Levi Shift: inner vector inverse levi shift
-- statement:
--   The Levi Shift construction uses the inner vector inverse levi shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TruncationFamilyLeviShift.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TruncationFamilyLeviShift.lean#L67-L81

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
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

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

theorem GlobalTheory.LeviShift.inner_vector_inverse_levi_shift {k : ℕ} (π : Equiv.Perm (Fin k)) (ε : Fin k → SignTypeˣ) (j : Fin k) (H : A0 k) :
    inner ℝ (vec (invSV π ε (stdVec j))) (inverseChamberMap π ε H) = ∑ i ∈ Finset.Iic j, H i := by sorry
