-- Prove2me | Theorems.hex_13.hex_fd.Thm_GlobalTheory_RallisIP_Model_hypotheses_inhabited
-- name    : GlobalTheory.RallisIP.Model.hypotheses_inhabited
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:56:36.148434+00:00
-- url     : https://prove2.me/theorems/13fdb1d5-3e78-5490-8ca1-e7094ca97b3e
-- title:
--   Model: hypotheses inhabited
-- statement:
--   The Model construction uses the hypotheses inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/PeterssonLiftSmulMeasure.lean#L32-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/PeterssonLiftSmulMeasure.lean#L32-L64

import Mathlib
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_07.hex_99.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsTraceClassOfRankZero
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PeterssonLiftSmulMeasure
import Theorems.hex_55.hex_db.Thm_GlobalTheory_ThetaMean_Model_hypotheses_inhabited

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate NNReal ENNReal
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.Cusp GlobalTheory.MixModel
open GlobalTheory.Mem.Th (InfF CptF)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (delta swSec sZero IsKFinVec ThetaClause DoublingIso)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RallisIP GlobalTheory.RallisIP.Model
variable {D : D7} {A B : HSp D}

theorem GlobalTheory.RallisIP.Model.hypotheses_inhabited (H : GlobalTheory.Published.WeilRepresentationUnitaryPair) (D : D7) (hD : DoublingIso D) (n k : ℕ) :
    ∃ (A B : HSp D) (ψ : AddChar (AF D.host.F) ℂ) (χA χB : (AE D)ˣ →* Circle)
      (ω : GA D A × GA D B →* Module.End ℂ (WO A B → ℂ))
      (ωd : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)) (a : GL (Fin A.rank) (AE D))
      (ν : Measure (WO A B)) (𝓕 : Set (WO A B)) (θ : InfF D) (C : CptF A) (m : Measure (GA D A)) (_ : m.IsHaarMeasure)
      (_ : m.IsMulRightInvariant) (mH : Measure (GA D B)) (U : Submodule ℂ (DividedPowerChartLift A m)),
      A.rank = n ∧ B.rank = k ∧ Formalism.MainNotions.SchurIrreducible.wittIdx B = 0 ∧ IsWeilDatumO ψ A B χA χB ω ∧
        IsWeilDatumO ψ (dblSp A) B 1 χB ωd ∧ ThetaClause ψ A B χB ω ωd ∧ IsMaj A a ∧ IsCovolOne (ratL B A) ν 𝓕 ∧
        IsInfFam θ ∧ A.SigOK ∧ IsCartanFrame A C ∧ mH.IsHaarMeasure ∧ IsIrredSubrep (RG A m) U ∧ U ≤ L2cusp A m ∧
        LowerLiftsZero m ψ B χA χB (AutMult.formsIn A m (A0 θ A C) U) ∧
        (fun _ => (1 : ℂ)) ∈ AutMult.formsIn A m (A0 θ A C) U := by sorry
