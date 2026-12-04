-- Prove2me | solution 1 for Formalism.IndefR.CxPass.lift_hypotheses_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:19:58.300043+00:00
-- url     : https://prove2.me/submissions/2fab84d5-f7d8-4d65-bb31-df47b7b75b48

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Definitions.hex_42.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRangeFamily
import Theorems.hex_61.hex_61.Thm_Formalism_IndefR_CxPass_lift_embeddings_span
import Theorems.hex_7b.hex_b8.Thm_Formalism_IndefR_Cx_CSDForm_csumForm_apply
import Theorems.hex_51.hex_69.Thm_Formalism_IndefR_Cx_CxData_jL_opL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)} {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3}
open LevelOperators
namespace Formalism.IndefR.CxPass
theorem _root_.solution {s : ℕ} (hok : A3.fam3.Ok3 s) (hK : X.KFormL) (cv : CrdV A3.fam3.amb3)
    (hcv : ∀ j t (x y : A3.fam3.amb3.FL j t), cv.hL j t x y = CSDForm.csumForm (A3.fam3.F.L j t).S x y)
    (hJ : X.JIsoL cv) {gW : ∀ j, Representation ℂ G (X.W j)} (hU : LiftActionUnitary X gW) (hG : LiftGroupEquivariance A3 X gW)
    (j : A3.fam3.base3.J) (t : A3.fam3.base3.Tup) :
    Hyp A3.fam3.base3.v0.embedding (X.jL j t) (A3.fam3.F.L j t).r (fun g => X.opLC j t (Sum.inr g)) (gW j) (X.θ' j t) where
  sp := lift_embeddings_span hK j t
  jr g x := X.jL_opL hK j t (Sum.inr g) x
  iso g x y := by
    rw [hJ j t, hJ j t, hcv, hcv, CSDForm.csumForm_apply, CSDForm.csumForm_apply, (hok.ok2.lifts j t).act.unitary]
  eq g x := hG j t g x
  u := hU j
end Formalism.IndefR.CxPass
