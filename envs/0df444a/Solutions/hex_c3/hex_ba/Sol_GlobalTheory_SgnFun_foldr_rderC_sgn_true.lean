-- Prove2me | solution 1 for GlobalTheory.SgnFun.foldr_rderC_sgn_true
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:09:22.648602+00:00
-- url     : https://prove2.me/submissions/12bb0ad9-ed00-4af1-91a8-8a3d550df0e7

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
import Theorems.hex_5d.hex_f1.Thm_GlobalTheory_SgnIdent_gramAt_neg_eq
import Theorems.hex_3c.hex_3d.Thm_GlobalTheory_SgnFun_inv_neg_sq
import Theorems.hex_b2.hex_fe.Thm_GlobalTheory_SgnFun_rder_sgn_true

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

private theorem pullbackRderC (hL : SgnLaw θ true V) (τ : D.what₂.Tau) (Z : Matrix (Fin V.rank) (Fin V.rank) ℂ)
    (f : GA D V → ℂ) :
    RderC θ (sgn true V) τ Z (fun g => f (ofSgn true V g)) = fun g => RderC θ V τ Z f (ofSgn true V g) := by
  have hGram : gramAt D (sgn true V) τ = -gramAt D V τ :=
    GlobalTheory.SgnIdent.gramAt_neg_eq V τ
  have hConj : conjAt (sgn true V) τ Z = conjAt V τ Z := by
    unfold conjAt
    rw [hGram, GlobalTheory.SgnFun.inv_neg_sq]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  funext g
  simp only [RderC, hConj, GlobalTheory.SgnFun.rder_sgn_true hL, Pi.add_apply, Pi.smul_apply]

theorem solution (hL : SgnLaw θ true V) (τ : D.what₂.Tau) :
    ∀ (n : ℕ) (Zs : Fin n → Matrix (Fin V.rank) (Fin V.rank) ℂ) (f : GA D V → ℂ),
      (List.ofFn fun a => RderC θ (sgn true V) τ (Zs a)).foldr (fun F acc => F acc) (fun g => f (ofSgn true V g)) =
        fun g => (List.ofFn fun a => RderC θ V τ (Zs a)).foldr (fun F acc => F acc) f (ofSgn true V g)
  | 0, _, _ => rfl
  | n + 1, Zs, f => by
    rw [List.ofFn_succ, List.ofFn_succ, List.foldr_cons, List.foldr_cons,
      solution hL τ n (fun i => Zs i.succ) f, pullbackRderC hL]
