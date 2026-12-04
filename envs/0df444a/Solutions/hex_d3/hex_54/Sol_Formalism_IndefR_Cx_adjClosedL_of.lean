-- Prove2me | solution 1 for Formalism.IndefR.Cx.adjClosedL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:30:37.97826+00:00
-- url     : https://prove2.me/submissions/2ecd068d-bbf2-461f-9d6c-354bbeba79cc

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_75.hex_dd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxToPkgFamIn
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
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
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
variable {A : FamIn K G Pl0 T m} {P0 : Subgroup G} {ψ0 : P0 →* Kˣ} {P1 : Subgroup G} {ψ1 : P1 →* Kˣ}
  {Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)} {Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs)}
  {Zsc : DefSub A.fam.amb → IndefScale A.fam.base}
namespace Formalism.IndefR.Cx
theorem _root_.solution {X : CxData A.fam.amb} {s : ℕ} (hok : A.fam.Ok s) (hH : HeckeRatAllL A) (hK : X.KFormL)
    (hJ : X.JIsoL (cvOf A P0 ψ0 P1 ψ1)) : X.AdjClosedL := by
  intro j t i
  rcases i with p | g
  · obtain ⟨p', hp'⟩ := (hH j t).adj p
    exact ⟨Sum.inl p', X.opLC_adjoint hK (cvOf A P0 ψ0 P1 ψ1) hJ j t (Sum.inl p) (Sum.inl p') fun f f' => hp' f f'⟩
  · exact ⟨Sum.inr g⁻¹, X.opLC_adjoint hK (cvOf A P0 ψ0 P1 ψ1) hJ j t (Sum.inr g) (Sum.inr g⁻¹)
      fun f f' => csum_act_inv (hok.lifts j t).act g f f'⟩
end Formalism.IndefR.Cx
