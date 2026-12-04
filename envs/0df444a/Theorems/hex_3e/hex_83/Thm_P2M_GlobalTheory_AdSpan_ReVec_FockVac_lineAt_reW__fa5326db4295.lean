-- Prove2me | Theorems.hex_3e.hex_83.Thm_P2M_GlobalTheory_AdSpan_ReVec_FockVac_lineAt_reW__fa5326db4295
-- name    : P2M_GlobalTheory_AdSpan_ReVec_FockVac_lineAt_reW__fa5326db4295
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:29.939346+00:00
-- url     : https://prove2.me/theorems/3e83ec57-e662-5338-b9ce-14375bb4e457
-- title:
--   P2 M Global Theory Ad Span Re Vec Fock Vac line At re W  fa5326db4295: P2 M Global Theory Ad Span Re Vec Fock Vac line At re W  fa5326db4295
-- statement:
--   The P2 M Global Theory Ad Span Re Vec Fock Vac line At re W  fa5326db4295 construction uses the P2 M Global Theory Ad Span Re Vec Fock Vac line At re W  fa5326db4295 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsFockVacuumAtReframeFunctionOnHoms.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsFockVacuumAtReframeFunctionOnHoms.lean#L54-L58

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapAFrPMulFrPinv
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_0c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacuumAtReframeFunctionOnHoms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open GlobalTheory.AdSpan.ReVec
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.ReVec GlobalTheory.AdSpan.ReVec.FockVac
variable {D : D7}

theorem P2M_GlobalTheory_AdSpan_ReVec_FockVac_lineAt_reW__fa5326db4295 {θ : InfFam D} (hθ : IsInfFam θ) (S T : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V)
    (τ : D.what₂.Tau) (z : Matrix (Fin T.rank) (Fin (reS S b).rank) ℂ) (t : ℝ) :
    reW S T b (lineAt θ τ z t) =
      lineAt θ τ (HMul.hMul (α := Matrix (Fin T.rank) (Fin S.rank) ℂ) z ((frPinv S b).map (tauE D τ))) t := by sorry

alias «GlobalTheory».«AdSpan».«ReVec».«FockVac».«lineAt_reW'» := P2M_GlobalTheory_AdSpan_ReVec_FockVac_lineAt_reW__fa5326db4295
