-- Prove2me | solution 1 for GlobalTheory.ConstPoint.exists_constPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:04:17.451163+00:00
-- url     : https://prove2.me/submissions/4f1dff97-2203-460d-942d-e5227ceca3b4

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Theorems.hex_ea.hex_f8.Thm_GlobalTheory_ConstPoint_valR_iso_trans
import Theorems.hex_b8.hex_b5.Thm_GlobalTheory_ConstPoint_valR_g_self
import Theorems.hex_11.hex_67.Thm_GlobalTheory_ConstPoint_unit_rearrange
import Theorems.hex_7c.hex_08.Thm_GlobalTheory_ConstPoint_exists_gtPt_const
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_e5.hex_af.Thm_GlobalTheory_FormalPoint_existsUnique_isPointOf
import Theorems.hex_a9.hex_ae.Thm_GlobalTheory_FormalValue_isFormalPt_of_forall
import Theorems.hex_61.hex_f3.Thm_GlobalTheory_FormalValue_isUnit_valR
import Theorems.hex_32.hex_1d.Thm_GlobalTheory_FormalValue_tau_trans
import Theorems.hex_0b.hex_eb.Thm_GlobalTheory_FormalValue_valR_spMap
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] {Y : Model Xo c β} {b : O →+* ℂ}
  {a : ArcIn D l β ℂ b} {χ : Sp ℂ⟦X⟧ ⟶ Y.X}
namespace GlobalTheory.ConstPoint
theorem _root_.solution (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := ℂ)) PowerSeries.X χ)
    {n : ℕ} (u : HolUnif a.D₀.P.A a.D₀.P.L n) (g₀ : Out.GtPtF a.D₀ ℂ) (z : Fin n → ℂ)
    (hz : (show Sp ℂ ⟶ _ from g₀.b.left) = (u.ex z).left) :
    ∃ (g : Out.GtPt W.P.D.toPre (Over.mk (spMap (algebraMap ℂ⟦X⟧ ℂ⟦X⟧))))
      (x : Over.mk (spMap (algebraMap ℂ⟦X⟧ ℂ⟦X⟧)) ⟶ W.t.G) (τ : W.P.U.LG.L.ι → ℂ⟦X⟧),
      (∀ y, GenRelR (A := ℂ⟦X⟧) W.w (g.s (W.e y)) (LB.pullGen _ _ _ (g₀.s y) (spMap (PowerSeries.C (R := ℂ))))) ∧
      FormalPoint.IsPointOf W.P.U.toUnifPre g x ∧
      FormalValue.IsFormalPt W.P.U.toUnifPre
        ((Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}).map (algebraMap ℂ⟦X⟧ ℂ⟦X⟧)) g x.left ∧
      ∀ (jL : W.P.U.LG.L.ι) (jM : W.P.D.toPre.P.L.ι) (j₀ : a.D₀.P.L.ι), ⊤ ≤ x.left ⁻¹ᵁ W.P.U.LG.L.U jL →
        ⊤ ≤ g.b.left ⁻¹ᵁ (LB.div (a.D₀.P.L.pull W.φ) W.P.D.toPre.P.L).U (fun _ => j₀, jM) →
        valR (A := ℂ⟦X⟧) g.b.left _ (W.w.s (fun _ => j₀, jM)).val * τ jL =
          (FormalValue.tau W.P.U.toUnifPre ((Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}).map (algebraMap ℂ⟦X⟧ ℂ⟦X⟧))
            x.left jL jM).val * PowerSeries.C (u.fr j₀ z) := by
  haveI : IsAdicComplete ((Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}).map (algebraMap ℂ⟦X⟧ ℂ⟦X⟧)) ℂ⟦X⟧ := by
    rw [Algebra.algebraMap_self, Ideal.map_id]; infer_instance
  obtain ⟨g, hg⟩ := exists_gtPt_const W g₀
  obtain ⟨x, hx, -⟩ := FormalPoint.existsUnique_isPointOf W.P.U.toUnifPre (φ := algebraMap ℂ⟦X⟧ ℂ⟦X⟧) g
  have hf : FormalValue.IsFormalPt W.P.U.toUnifPre
      ((Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}).map (algebraMap ℂ⟦X⟧ ℂ⟦X⟧)) g x.left :=
    FormalValue.isFormalPt_of_forall (Over.w x) fun e xe h => ⟨h, hx e _ _ xe h⟩
  let p : Sp ℂ⟦X⟧ ⟶ W.P.D.toPre.P.A.left := g.b.left
  have hp : p ≫ W.φ = spMap (PowerSeries.C (R := ℂ)) ≫ (u.ex z).left := by
    rw [← hz]; exact (hg 0).1 2
  obtain ⟨k, hk⟩ := exists_chart W.P.D.toPre.P.isLB (p (cpt _))
  obtain ⟨i, hi⟩ := exists_chart a.D₀.P.isLB (W.φ (p (cpt _)))
  have hki : ⊤ ≤ p ⁻¹ᵁ (LB.div (a.D₀.P.L.pull W.φ) W.P.D.toPre.P.L).U (fun _ => i, k) :=
    (top_le_iff_cpt _ _).2 ⟨mem_pull.2 hi, hk⟩
  obtain ⟨ω, hω⟩ := FormalValue.isUnit_valR p _ hki (W.w.s (fun _ => i, k))
  refine ⟨g, x, fun jL => (ω⁻¹).val * ((FormalValue.tau W.P.U.toUnifPre
    ((Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}).map (algebraMap ℂ⟦X⟧ ℂ⟦X⟧)) x.left jL k).val * PowerSeries.C (u.fr i z)),
    hg, hx, hf, fun jL jM j₀ hL hM => ?_⟩
  have m := (top_le_iff_cpt p _).1 hM
  have hM' : ⊤ ≤ p ⁻¹ᵁ W.P.D.toPre.P.L.U jM := (top_le_iff_cpt _ _).2 m.2
  have hk' : ⊤ ≤ p ⁻¹ᵁ W.P.D.toPre.P.L.U k := (top_le_iff_cpt _ _).2 hk
  have e₁ := FormalValue.tau_trans hf hL hL hM' hk'
  rw [valR_g_self W.P.U.LG.isLB _ hL, _root_.one_mul] at e₁
  have e₂ := valR_iso_trans W.spec.2.1 p hM hki
  have h₀ : ⊤ ≤ (u.ex z).left ⁻¹ᵁ (a.D₀.P.L.U j₀ ⊓ a.D₀.P.L.U i) := by
    have : (p ≫ W.φ) (cpt _) ∈ a.D₀.P.L.U j₀ ⊓ a.D₀.P.L.U i := ⟨mem_pull.1 m.1, hi⟩
    rw [hp] at this
    intro y _
    have e : y = spMap (PowerSeries.C (R := ℂ)) (cpt _) := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    rw [e]; exact this
  have e₃ : PowerSeries.C (u.fr j₀ z) = valR (p ≫ W.φ) _ (a.D₀.P.L.g j₀ i).val * PowerSeries.C (u.fr i z) := by
    rw [hp, FormalValue.valR_spMap _ _ _ h₀, u.fr_compat j₀ i z h₀, map_mul]
    rfl
  rw [← hω] at e₂
  exact unit_rearrange e₁ e₂ e₃
end GlobalTheory.ConstPoint
