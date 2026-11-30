-- Prove2me | solution 1 for GlobalTheory.ArcPts.differentiable_ev_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:38:19.07022+00:00
-- url     : https://prove2.me/submissions/a2ebe9d0-7d35-4c77-aa9e-81246186b520

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_7a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFormalConvergence
import Theorems.hex_13.hex_84.Thm_GlobalTheory_ArcPts_fsum_mem_halfRing
import Theorems.hex_7b.hex_59.Thm_GlobalTheory_AnArc_differentiable_Sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPts
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O} {T : ℝ} (hT : A.IsConvLine T) {j : ℕ} [NeZero j]
include hT
namespace GlobalTheory.ArcPts
theorem _root_.solution (f : A.V → Conv.halfRing T) (hf : IsComb A j (Conv.halfRing T) (fun v => f v))
    (w : ℂ) (hw : T < w.im) : Differentiable ℂ (fun v => Conv.ev T w hw (f v)) := by
  obtain ⟨n, r, α, th, h1, h2⟩ := hf
  have key : (fun v => Conv.ev T w hw (f v)) =
      fun v => ∑ i, Conv.ev T w hw ⟨r i, (h1 i).1⟩ * A.Sum j (α i) (th i) w v := by
    funext v
    choose hm hv using fun i => fsum_mem_halfRing hT (h1 i).2 v
    have e : f v = ∑ i, (⟨r i, (h1 i).1⟩ : Conv.halfRing T) * ⟨_, hm i⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      exact h2 v
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hv i w hw]
  rw [key]
  exact Differentiable.fun_sum fun i _ =>
    (AnArc.differentiable_Sum hT (NeZero.ne j) (h1 i).2 hw).const_mul _
end GlobalTheory.ArcPts
