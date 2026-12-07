-- Prove2me | solution 2 for GlobalTheory.SgnFun.foldr_rderC_sgn_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:21:14.950527+00:00
-- url     : https://prove2.me/submissions/0cc58709-efcf-4101-81f6-362e99d672df

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
import Theorems.hex_24.hex_8a.Thm_GlobalTheory_SgnFun_rderC_sgn_true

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
namespace GlobalTheory.SgnFun
theorem _root_.solution (hL : SgnLaw θ true V) (τ : D.what₂.Tau) :
    ∀ (n : ℕ) (Zs : Fin n → Matrix (Fin V.rank) (Fin V.rank) ℂ) (f : GA D V → ℂ),
      (List.ofFn fun a => RderC θ (sgn true V) τ (Zs a)).foldr (fun F acc => F acc) (fun g => f (ofSgn true V g)) =
        fun g => (List.ofFn fun a => RderC θ V τ (Zs a)).foldr (fun F acc => F acc) f (ofSgn true V g)
  | 0, _, _ => rfl
  | n + 1, Zs, f => by
    rw [List.ofFn_succ, List.ofFn_succ, List.foldr_cons, List.foldr_cons,
      solution hL τ n (fun i => Zs i.succ) f, rderC_sgn_true hL]
end GlobalTheory.SgnFun
