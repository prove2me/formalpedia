-- Prove2me | solution 1 for Formalism.IndefR.Cx.lift_adjoint_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:07:25.221505+00:00
-- url     : https://prove2.me/submissions/c6631ddf-67f0-4368-a228-64ea5e0bb766

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_58.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartFamily
import Theorems.hex_48.hex_c8.Thm_Formalism_IndefR_Cx_CxData_opLC_adjoint
import Theorems.hex_17.hex_06.Thm_Formalism_IndefR_Cx_csum_act_inv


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
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} {P0 : Subgroup G} {ψ0 : P0 →* Kˣ} {P1 : Subgroup G} {ψ1 : P1 →* Kˣ}
  {Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs)} {Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)}
  {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3}
namespace Formalism.IndefR.Cx
theorem _root_.solution {X : CxData A3.fam3.amb3} {s : ℕ} (hok : A3.fam3.Ok3 s)
    (hH : ∀ j t, (A3.A.fam.L j t).OkH ∧ (A3.liftI j t).InertRationalAdjoint) (hK : X.KFormL)
    (hJ : X.JIsoL (cvOf3 A3 P0 ψ0 P1 ψ1)) : X.AdjClosedL := by
  intro j t i
  rcases i with (p | k) | g
  · obtain ⟨p', hp'⟩ := (hH j t).1.adj p
    exact ⟨Sum.inl (Sum.inl p'), X.opLC_adjoint hK (cvOf3 A3 P0 ψ0 P1 ψ1) hJ j t (Sum.inl (Sum.inl p))
      (Sum.inl (Sum.inl p')) fun f f' => hp' f f'⟩
  · obtain ⟨k', hk'⟩ := (hH j t).2.adj k
    exact ⟨Sum.inl (Sum.inr k'), X.opLC_adjoint hK (cvOf3 A3 P0 ψ0 P1 ψ1) hJ j t (Sum.inl (Sum.inr k))
      (Sum.inl (Sum.inr k')) fun f f' => hk' f f'⟩
  · exact ⟨Sum.inr g⁻¹, X.opLC_adjoint hK (cvOf3 A3 P0 ψ0 P1 ψ1) hJ j t (Sum.inr g) (Sum.inr g⁻¹)
      fun f f' => csum_act_inv (hok.ok2.lifts j t).act g f f'⟩
end Formalism.IndefR.Cx
