-- Prove2me | solution 1 for Formalism.IndefR.Cx.isoR_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:44:14.571165+00:00
-- url     : https://prove2.me/submissions/af7d9890-1ab7-4806-8d14-7a6f2ca2804d

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_75.hex_dd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxToPkgFamIn
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Theorems.hex_56.hex_bc.Thm_Formalism_IndefR_Cx_BlockGood_csum_toF_at
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj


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
theorem _root_.solution {X : CxData A.fam.amb} {s : ℕ} (hok : A.fam.Ok s) (hJ : X.JIsoR (cvOf A P0 ψ0 P1 ψ1))
    (hn : NPTie X P0 P1) (b : Bool) : X.IsoR (crdOf A P0 ψ0 P1 ψ1 Dc Sp Zsc) b := by
  intro t x y
  rw [hJ t]
  cases b
  · rw [hn.1]
    exact BlockGood.csum_toF_at (A.fam.R t) hok.conj (hok.what₂ t) (A.fam.lvl P0 ψ0) hok.irr (X.zs.Z t) x y
  · rw [hn.2]
    exact BlockGood.csum_toF_at (A.fam.R t) hok.conj (hok.what₂ t) (A.fam.lvl P1 ψ1) hok.irr (X.zs.Z t) x y
end Formalism.IndefR.Cx
