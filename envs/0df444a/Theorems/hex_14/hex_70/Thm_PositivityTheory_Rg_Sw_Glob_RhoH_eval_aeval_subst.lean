-- Prove2me | Theorems.hex_14.hex_70.Thm_PositivityTheory_Rg_Sw_Glob_RhoH_eval_aeval_subst
-- name    : PositivityTheory.Rg.Sw.Glob.RhoH.eval_aeval_subst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:16:05.281197+00:00
-- url     : https://prove2.me/theorems/147090f2-6242-5c80-a39f-0fe1be4c0811
-- title:
--   Rho H: eval aeval subst
-- statement:
--   The Rho H construction uses the eval aeval subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocRhoC.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocRhoC.lean#L21-L26

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_1b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockPolynomialSchwartzKilledByLongAnnihilation
import Definitions.hex_34.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGaussIndicator
import Definitions.hex_8b.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRhoC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AdelicU GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.RhoH
variable {D : D7} {n : ℕ}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

theorem PositivityTheory.Rg.Sw.Glob.RhoH.eval_aeval_subst {σ τ' : Type} (x : τ' → ℂ) (f : σ → MvPolynomial τ' ℂ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (MvPolynomial.aeval f p) = MvPolynomial.eval (fun v => MvPolynomial.eval x (f v)) p := by sorry
