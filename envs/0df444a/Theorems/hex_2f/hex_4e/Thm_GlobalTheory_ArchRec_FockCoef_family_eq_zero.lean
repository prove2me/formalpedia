-- Prove2me | Theorems.hex_2f.hex_4e.Thm_GlobalTheory_ArchRec_FockCoef_family_eq_zero
-- name    : GlobalTheory.ArchRec.FockCoef.family_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:12:07.754729+00:00
-- url     : https://prove2.me/theorems/2f4ed85f-5c6e-59d2-aa11-8e094b6b0365
-- title:
--   Fock Coef: family eq zero
-- statement:
--   The Fock Coef construction uses the family eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsMatrixCoefficientsEqFockRepresentatio.lean#L54-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsMatrixCoefficientsEqFockRepresentatio.lean#L54-L111

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_43.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContra
import Definitions.hex_53.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnalyticOnNhdOrbitOfDerivSeqNormEq
import Definitions.hex_77.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticOnNhdOrbitPol
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembers
import Definitions.hex_7e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartan
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsMatrixCoefficientsEqFockRepresentatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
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
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.FockCoef

theorem GlobalTheory.ArchRec.FockCoef.family_eq_zero {p q : ℕ} (T : GrpData p q) (hgen : Subgroup.closure (T.expt '' upq p q) = ⊤) {V : Type}
    (D : T.G → V → ℂ) (a : Mat p q → V → V)
    (hder : ∀ Y ∈ upq p q, ∀ g u, HasDerivAt (fun t : ℝ => D (g * T.expt (t • Y)) u) (D g (a Y u)) 0)
    (hb : ∀ Y ∈ upq p q, ∀ u, ∃ C r : ℝ, 0 < r ∧ ∀ k g, ‖D g ((a Y)^[k] u)‖ ≤ C * (k.factorial : ℝ) / r ^ k)
    (h1 : ∀ u, D 1 u = 0) (g : T.G) : ∀ u, D g u = 0 := by sorry
