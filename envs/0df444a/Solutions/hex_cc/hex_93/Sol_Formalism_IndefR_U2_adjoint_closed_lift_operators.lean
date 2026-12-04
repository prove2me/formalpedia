-- Prove2me | solution 1 for Formalism.IndefR.U2.adjoint_closed_lift_operators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:14:22.568764+00:00
-- url     : https://prove2.me/submissions/f2ff718b-fdbc-4986-8614-140ba708ccd8

import Mathlib
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
import Theorems.hex_48.hex_c8.Thm_Formalism_IndefR_Cx_CxData_opLC_adjoint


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
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3}
namespace Formalism.IndefR.U2
theorem _root_.solution (hH : ∀ j t, (A3.A.fam.L j t).OkH ∧ (A3.liftI j t).InertRationalAdjoint) (hK : X.KFormL)
    {P0 : Subgroup G} {ψ0 : P0 →* Kˣ} {P1 : Subgroup G} {ψ1 : P1 →* Kˣ}
    (hJ : X.JIsoL (cvOf3 A3 P0 ψ0 P1 ψ1)) (j : Fin m) : AdjClosed (liftHeckeOperators A3 X j) := by
  intro i
  rcases i with p | k
  · obtain ⟨p', hp'⟩ := (hH j A3.A.fam.μ0).1.adj p
    exact ⟨Sum.inl p', X.opLC_adjoint hK (cvOf3 A3 P0 ψ0 P1 ψ1) hJ j A3.A.fam.μ0 (Sum.inl (Sum.inl p))
      (Sum.inl (Sum.inl p')) fun f f' => hp' f f'⟩
  · obtain ⟨k', hk'⟩ := (hH j A3.A.fam.μ0).2.adj k
    exact ⟨Sum.inr k', X.opLC_adjoint hK (cvOf3 A3 P0 ψ0 P1 ψ1) hJ j A3.A.fam.μ0 (Sum.inl (Sum.inr k))
      (Sum.inl (Sum.inr k')) fun f f' => hk' f f'⟩
end Formalism.IndefR.U2
