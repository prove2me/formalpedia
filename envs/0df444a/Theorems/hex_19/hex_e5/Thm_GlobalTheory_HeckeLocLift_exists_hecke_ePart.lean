-- Prove2me | Theorems.hex_19.hex_e5.Thm_GlobalTheory_HeckeLocLift_exists_hecke_ePart
-- name    : GlobalTheory.HeckeLocLift.exists_hecke_ePart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:37:35.319778+00:00
-- url     : https://prove2.me/theorems/19e508fd-9c90-50fd-80ec-74f72c4faaf5
-- title:
--   Hecke Loc Lift: exists hecke e Part
-- statement:
--   The Hecke Loc Lift construction uses the exists hecke e Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHeckeElementIdempotentPartSplitPlaceLattic.lean#L32-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHeckeElementIdempotentPartSplitPlaceLattic.lean#L32-L71

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHeckeDoubleCosetCardGaussBinom
import Definitions.hex_77.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalMatrixChartSplitIdempotentCompletionStatement
import Definitions.hex_a0.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentPartCompletedLatticeLocalChartStatement
import Definitions.hex_77.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalHeckeMatrixIntermediateLatticeStatement
import Definitions.hex_26.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeElementIdempotentPartSplitPlaceLattic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.HeckeLocLift
open IsDedekindDomain Formalism.L2.NTheta
open scoped Matrix

theorem GlobalTheory.HeckeLocLift.exists_hecke_ePart : ∀ (D : D7) (V : HSp D) (P : Formalism.L2.DIV.Pl D.host.E) (e : AE D) (ϖ : 𝓞 D.host.E) (k : ℕ) (g : GA D V)
    (M : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)),
    Formalism.L2.NTheta.IsIdemAt e P → ϖ ∈ P.asIdeal → ϖ ∉ P.asIdeal ^ 2 →
    P.asIdeal • latG V g ≤ M → M ≤ latG V g →
    M.toAddSubgroup.relIndex (latG V g).toAddSubgroup = Ideal.absNorm P.asIdeal ^ k →
    ∃ a₀ : GA D V, Formalism.L2.NTheta.IsHeckeElt V e (ϖ : D.host.E) k a₀ ∧ ∀ v ∈ latG V g,
      (finPart D e • finVec V v ∈ latGHat V (g * a₀) ↔
        finPart D e • finVec V v ∈ GlobalTheory.AdLat.hat D.host.F (M : Set (Fin V.rank → D.host.E))) := by sorry
