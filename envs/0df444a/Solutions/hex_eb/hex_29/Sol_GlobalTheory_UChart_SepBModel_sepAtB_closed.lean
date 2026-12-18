-- Prove2me | solution 1 for GlobalTheory.UChart.SepBModel.sepAtB_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:38:06.134015+00:00
-- url     : https://prove2.me/submissions/3c0371d8-8e2d-4bd2-8270-901fdf03d385

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_fa.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusMemOfSepAtBTate
import Theorems.hex_9e.hex_b2.Thm_GlobalTheory_UChart_SepBModel_sepAtB_iff_of_range
import Theorems.hex_3d.hex_3b.Thm_GlobalTheory_Ex_UnitNorm_s_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UChart GlobalTheory.UChart.SepBModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
namespace GlobalTheory.UChart.SepBModel
theorem _root_.solution {Xo : Moduli Dw l} {c : Coeff l} {φ : InvFun (𝓞 E)} {V : Type} [CommRing V] [IsDomain V]
    [IsLocalRing V] (C : MonoFam Xo c φ V) {N : ℕ} (s : Fin C.m ⊕ Fin N → V) (τ₀ : Gens C.P.D.toPre)
    (hs : ∀ i, s (.inl i) = C.s i) : SepAtB C.P.D.toPre τ₀ s (residue V) ⊤ :=
  (sepAtB_iff_of_range _ _ _ _ ⊤ fun _ => Subfield.mem_top _).2 fun i => by
    rw [hs]; exact (residue_eq_zero_iff _).2 (C.s_mem i)
end GlobalTheory.UChart.SepBModel
