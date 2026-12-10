-- Prove2me | Theorems.hex_15.hex_39.Thm_GlobalTheory_SplitFactorIdem_cT_sub
-- name    : GlobalTheory.SplitFactorIdem.cT_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T21:10:20.745816+00:00
-- url     : https://prove2.me/theorems/15397ef2-bb1a-5666-a4d8-fb7cd4f057f9
-- title:
--   Split Factor Idem: c T sub
-- statement:
--   The Split Factor Idem construction uses the c T sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicIdempotentOfSplitFactor.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicIdempotentOfSplitFactor.lean#L120-L122

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticTraceFromModelStatement
import Definitions.hex_02.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIdempotentOfSplitFactor
import Theorems.hex_17.hex_ec.Thm_GlobalTheory_Core_Rk_IwArch_cT_sub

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
open GlobalTheory.TruncKer GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt GlobalTheory.Chamber GlobalTheory.Cusp
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitFactorIdem
open GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.SplitFactorIdem.cT_sub (σ : E →+* E) (X Y : Matrix (Fin n) (Fin n) E) :
    Formalism.UG.cT σ (X - Y) = Formalism.UG.cT σ X - Formalism.UG.cT σ Y := by sorry
