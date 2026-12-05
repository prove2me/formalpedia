-- Prove2me | Theorems.hex_0b.hex_9d.Thm_GlobalTheory_SgnFun_gelf_sgn_true
-- name    : GlobalTheory.SgnFun.gelf_sgn_true
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:51:50.643135+00:00
-- url     : https://prove2.me/theorems/0b9d1c83-14ad-500f-b3eb-ac1b5b471bbf
-- title:
--   Sgn Fun: gelf sgn true
-- statement:
--   The Sgn Fun construction uses the gelf sgn true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AutomorphicCuspFormsHermitianSpaceSignTwist.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AutomorphicCuspFormsHermitianSpaceSignTwist.lean#L66-L71

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.SgnFun
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}

theorem GlobalTheory.SgnFun.gelf_sgn_true (hL : SgnLaw θ true V) (τ : D.what₂.Tau) (k : ℕ) (f : GA D V → ℂ) :
    gelf θ (sgn true V) τ k (fun g => f (ofSgn true V g)) = fun g => gelf θ V τ k f (ofSgn true V g) := by sorry
