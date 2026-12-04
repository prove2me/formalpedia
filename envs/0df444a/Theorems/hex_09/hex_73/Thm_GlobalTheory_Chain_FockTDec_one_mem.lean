-- Prove2me | Theorems.hex_09.hex_73.Thm_GlobalTheory_Chain_FockTDec_one_mem
-- name    : GlobalTheory.Chain.FockTDec.one_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:11:19.923429+00:00
-- url     : https://prove2.me/theorems/0973bfe5-2e90-5a09-923d-8c9b1ed8c08a
-- title:
--   Fock TDec: one mem
-- statement:
--   The Fock TDec construction uses the one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockTargetGlActionEqQuadraticAddNonRaising.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockTargetGlActionEqQuadraticAddNonRaising.lean#L27-L27

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_4a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockTargetGlActionEqQuadraticAddNonRaising
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.FockTDec
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {σ : Type}

theorem GlobalTheory.Chain.FockTDec.one_mem : (1 : Module.End ℂ (MvPolynomial σ ℂ)) ∈ nonRaising σ := by sorry
