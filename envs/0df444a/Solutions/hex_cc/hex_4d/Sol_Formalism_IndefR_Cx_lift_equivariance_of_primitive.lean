-- Prove2me | solution 1 for Formalism.IndefR.Cx.lift_equivariance_of_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:39:06.22015+00:00
-- url     : https://prove2.me/submissions/8a8be37e-643e-4ee1-86d4-2ffa7fbd3b87

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_58.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartFamily
import Theorems.hex_40.hex_6d.Thm_Formalism_IndefR_Cx_part_iff_lifts3
import Theorems.hex_aa.hex_3e.Thm_Formalism_IndefR_Cx_CxData_tC_cpt_eq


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
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3}
variable (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* Kˣ)
  (Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs)) (Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs))
  (Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3)
namespace Formalism.IndefR.Cx
theorem _root_.solution (hL : X.KFormL) (hst : X.zs.Stable) {s : ℕ} (hOk : A3.fam3.Ok3 s)
    {hW : ∀ j t, (A3.liftI j t).OpIx → Module.End ℂ (X.W j)} (hH : HeckeIntertwiningLifts A3 X hW) (b : Bool) :
    X.H3W (crdOf3 A3 P0 ψ0 P1 ψ1 Dc Sp Zsc) b := by
  intro j p x
  rw [CxData.tC_cpt_eq]
  cases b
  · exact part_iff_lifts3 hL hst hOk hH j p (A3.fam3.F.lvlA P0 ψ0) x
  · exact part_iff_lifts3 hL hst hOk hH j p (A3.fam3.F.lvlA P1 ψ1) x
end Formalism.IndefR.Cx
