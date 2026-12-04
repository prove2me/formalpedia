-- Prove2me | solution 1 for Formalism.IndefR.Cx.equivLifts_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:21:21.897309+00:00
-- url     : https://prove2.me/submissions/31452d72-10e8-4386-b065-c1a08192a9bc

import Mathlib
import Definitions.hex_75.hex_dd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxToPkgFamIn
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_cb.hex_fd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapPowSub
import Definitions.hex_7a.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_EigSumLeComapSemi
import Theorems.hex_aa.hex_3e.Thm_Formalism_IndefR_Cx_CxData_tC_cpt_eq
import Theorems.hex_81.hex_db.Thm_Formalism_IndefR_Cx_part_iff_lifts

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
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
variable (A : FamIn K G Pl0 T m) (X : CxData A.fam.amb)
variable {A X}
variable (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* Kˣ)
  (Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)) (Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs))
  (Zsc : DefSub A.fam.amb → IndefScale A.fam.base)
namespace Formalism.IndefR.Cx
theorem _root_.solution (hL : X.KFormL) (hst : X.zs.Stable) {s : ℕ} (hOk : A.fam.Ok s)
    {hW : ∀ j t, (A.fam.L j t).Pl × ℕ → Module.End ℂ (X.W j)} (hH : HeckeThetaL A X hW) (b : Bool) :
    X.H3W (crdOf A P0 ψ0 P1 ψ1 Dc Sp Zsc) b := by
  intro j p x
  rw [X.tC_cpt_eq]
  cases b
  · exact part_iff_lifts hL hst hOk hH j p (A.fam.lvlA P0 ψ0) x
  · exact part_iff_lifts hL hst hOk hH j p (A.fam.lvlA P1 ψ1) x
end Formalism.IndefR.Cx
