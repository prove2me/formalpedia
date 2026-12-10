-- Prove2me | solution 1 for GlobalTheory.LocM.Cht.goodIff_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T12:18:50.705062+00:00
-- url     : https://prove2.me/submissions/18658048-238e-4891-a0b7-127088a9d50b

import Mathlib
import Definitions.hex_ff.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemMaximalIdealBall
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ} {ct : At S κ p}
variable {Z : ct.Mdl} {y : DVP ct} {e : Ext y}
namespace GlobalTheory.LocM.Cht
theorem _root_.solution (h₁ : AbOfTrivSt) (h₂ : TrivOfAbSt) (ct : At S κ p) : GoodIff ct := fun Z x => by
  have e : Z.π (x.z (closedPoint ↥(intO ↥x.C.S))) = x.P.yt (closedPoint _) :=
    congrArg (fun f => f (closedPoint ↥(intO ↥x.C.S))) x.z_π
  rw [Mdl.abP, e]
  exact ⟨h₁ _ _ _ _ _ _ _ _ _ _ _ _ (ct.dat x) ct.hp, h₂ _ _ _ _ _ _ _ _ _ _ _ _ (ct.dat x) ct.hp⟩
end GlobalTheory.LocM.Cht
