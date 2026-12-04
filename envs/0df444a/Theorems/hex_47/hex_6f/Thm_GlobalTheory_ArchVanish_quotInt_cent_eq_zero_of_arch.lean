-- Prove2me | Theorems.hex_47.hex_6f.Thm_GlobalTheory_ArchVanish_quotInt_cent_eq_zero_of_arch
-- name    : GlobalTheory.ArchVanish.quotInt_cent_eq_zero_of_arch
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:16:36.648795+00:00
-- url     : https://prove2.me/theorems/476f89cd-749e-557d-ba81-7b25e071c73b
-- title:
--   Arch Vanish: quot Int cent eq zero of arch
-- statement:
--   The Arch Vanish construction uses the quot Int cent eq zero of arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RegularCentralizerNoncompact.lean#L128-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RegularCentralizerNoncompact.lean#L128-L139

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_3c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibrationStatement
import Definitions.hex_cd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularCentralizerNoncompact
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
open GlobalTheory GlobalTheory.ArchVanish
open GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
open Orb

theorem GlobalTheory.ArchVanish.quotInt_cent_eq_zero_of_arch (w : InfinitePlace F) (γ : GAd σ J) (hcomm : IsMulCommutative (cent γ))
    (dh : Measure (GAd σ J)) [dh.IsHaarMeasure] (dt : Measure (cent γ)) [dt.IsHaarMeasure]
    (da : Measure (GArch σ J w)) [da.IsHaarMeasure] (ds : Measure (cent (projArch σ J w γ))) [ds.IsHaarMeasure]
    (φ : GAd σ J → ℂ) (hi : GlobalTheory.AutomorphicL2Unitary.LeftInv (cent γ) φ)
    (hint : Integrable (GlobalTheory.AutomorphicL2Unitary.descend (cent γ) φ) (quotMeas (cent γ) dt dh))
    (h0 : ∀ z : (projArch σ J w).ker, quotInt (cent (projArch σ J w γ)) ds da (fun a => φ (archKerEquiv σ J w (a, z))) = 0) :
    quotInt (cent γ) dt dh φ = 0 := by sorry
