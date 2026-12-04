-- Prove2me | solution 1 for Formalism.IndefR.U2.eigCOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:45:31.847765+00:00
-- url     : https://prove2.me/submissions/e13cc5e2-efe0-4f45-8873-3c2bab77af15

import Mathlib
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
import Theorems.hex_6a.hex_72.Thm_Formalism_IndefR_U2_pairing_commutes_lift_operators
import Theorems.hex_cc.hex_93.Thm_Formalism_IndefR_U2_adjoint_closed_lift_operators
import Theorems.hex_59.hex_15.Thm_Formalism_IndefR_U2_goodL_stable
import Theorems.hex_d3.hex_8d.Thm_Formalism_IndefR_CxPass_lift_descent_at_lower_type
import Theorems.hex_82.hex_7a.Thm_Formalism_IndefR_U2_liftsFull_adj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.U2
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col Formalism.IndefR.Cx Formalism.IndefR.CxPass
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
namespace Formalism.IndefR.U2
theorem _root_.solution : @EigCOfStatement K _ _ _ G _ _ Pl0 I0 Ty T m := by
  intro A3 X s P0 ψ0 P1 ψ1 Dc Sp Zsc hW gW hDec hok hK hJ hRZ hH hTh hU hG hL0 hO j
  have hD : OrthDecomp (liftHeckeOperators A3 X j) (goodL A3 X P0 ψ0 P1 ψ1 j) (IxL A3 X P0 ψ0 P1 ψ1 j) :=
    hDec _ _ (liftHeckeOperators A3 X j) (goodL A3 X P0 ψ0 P1 ψ1 j) (pairing_commutes_lift_operators hok hK j)
      (adjoint_closed_lift_operators hH hK hJ j) (goodL_stable hok hH hK P0 ψ0 P1 ψ1 j)
  have hDn : X.DnLevL (cvOf3 A3 P0 ψ0 P1 ψ1) false :=
    lift_descent_at_lower_type (Dc := Dc) (Sp := Sp) (Zsc := Zsc) hok hK hJ hRZ hU hG hL0
  have hGI : GoodIn (X.θ' j A3.A.fam.μ0) (goodL A3 X P0 ψ0 P1 ψ1 j) (goodW A3 X j) :=
    fun x hx => hDn j A3.A.fam.μ0 ⟨x, hx, rfl⟩
  exact liftsFull_adj hD (fun i x => hTh.intw j A3.A.fam.μ0 i x) hGI (hO j)
end Formalism.IndefR.U2
