-- Prove2me | solution 1 for Formalism.L2.Rows.BaseDivisionAmbientCompatibility.center_idempotent_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:48:48.288052+00:00
-- url     : https://prove2.me/submissions/b310e094-539e-4620-b74f-a38dfcc71016

import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef
variable {D : D7} {Gp : Type} [Group Gp] [Fintype Gp] {Pl0 T : Type} {A : FamIn D.what₂.LL Gp Pl0 T D.R.m}
  {Y : DivX D} {p0 : BaseLevelRowSide D} {a0 : AmbForm D p0.s} {P0 : Subgroup Gp} {ψ0 : P0 →* D.what₂.LLˣ} {Ps : Subgroup Gp}
  {ψs : Ps →* D.what₂.LLˣ} {Zs : DefSub A.fam.amb} {S0 : IndefData (A.side P0 ψ0 Zs)} {S1 : IndefData (A.side Ps ψs Zs)}
  {Dc : DefCols (A.side Ps ψs Zs)} {Sp : SPer Dc} {C : ColData Dc Sp S1}
  {NuC : ∀ u, Submodule (𝓞 D.what₂.LL) (Fin (Dc.a u) → D.what₂.LL)} {I : DivisionCompatibilityData D A P0 ψ0 Ps ψs Zs S0 S1 p0 Dc}
  {JA : AmbIds D A p0.s a0 P0 ψ0 I.tup} {JM : MjHIds D A Y S0}
namespace Formalism.L2.Rows
namespace BaseDivisionAmbientCompatibility
theorem _root_.solution (H : BaseDivisionAmbientCompatibility D A Y p0 a0 P0 ψ0 Ps ψs Zs S0 S1 C NuC I JA JM) (t : T)
    (h : D.ntypes.e0 ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd))) (x : Fin (rDim D A P0 ψ0 t) → D.what₂.LL) :
    p0.s.cen (I.tup t) ⟨D.ntypes.e0, h⟩ (I.jA0 t x) = p0.s.eOp (I.tup t) (I.jA0 t x) := by
  rw [(H.div.base.forms t).op_eq x]
  exact H.cen0 t ⟨D.ntypes.e0, h⟩ (idemOf A.X) H.div.grp.e0 x
end BaseDivisionAmbientCompatibility
end Formalism.L2.Rows
