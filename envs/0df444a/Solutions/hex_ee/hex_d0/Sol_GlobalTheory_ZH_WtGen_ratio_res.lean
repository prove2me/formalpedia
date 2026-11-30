-- Prove2me | solution 1 for GlobalTheory.ZH.WtGen.ratio_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:58:37.662098+00:00
-- url     : https://prove2.me/submissions/18423df8-e88c-4221-aabb-608990e016b4

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_57.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupAlgebraSingleOneMemOfSpan
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowEqTorus
import Definitions.hex_2e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureSectionRatiosGenerateFunctions
import Theorems.hex_48.hex_0e.Thm_GlobalTheory_ZH_WtGen_isUnit_of_map
import Theorems.hex_68.hex_32.Thm_GlobalTheory_ZH_WtGen_pure_res
import Theorems.hex_ed.hex_5e.Thm_GlobalTheory_SecRatio_isUnit_res
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WtGen
open GlobalTheory.ZH.WtPart
variable {k : Type} [Field k] (Φ : FibPre k)
namespace GlobalTheory.ZH.WtGen
theorem _root_.solution {α : Φ.E.X} {φ φ₀ : (Φ.H 1).Sec} (hφ : Φ.Pure α φ) (hφ₀ : Φ.Pure 0 φ₀)
    {V W : Φ.E.B.left.Opens} (hV : Φ.D.q.left ⁻¹ᵁ V ≤ Out.nonzeroLocus φ₀) (hW : IsAffineOpen W)
    (hWV : W ≤ V) (l : Φ.N₀.ι) (h : W ≤ Φ.N₀.U l) {r : Γ(Φ.G.left, Φ.D.q.left ⁻¹ᵁ V)}
    (hr : IsRatio φ φ₀ _ r) : ∃ a : Γ(Φ.E.B.left, W),
      resG _ (Φ.D.q.left.preimage_mono hWV) r =
        (Φ.D.q.left.app W).hom a * mono Φ.D (Φ.ch l) W (h.trans (Φ.le l)) (Multiplicative.ofAdd α) ∧
      Φ.D.q.left ⁻¹ᵁ W ⊓ Out.nonzeroLocus φ ≤ Φ.D.q.left ⁻¹ᵁ Φ.E.B.left.basicOpen a := by
  obtain ⟨c, hc⟩ := pure_res Φ hφ l h
  obtain ⟨c₀, hc₀⟩ := pure_res Φ hφ₀ l h
  rw [ofAdd_zero, map_one, _root_.mul_one] at hc₀
  have hu := GlobalTheory.SecRatio.isUnit_res φ₀ l ((Φ.D.q.left.preimage_mono hWV).trans hV)
    (Φ.D.q.left.preimage_mono h)
  have hu' : IsUnit ((Φ.D.q.left.app W).hom c₀) := hc₀ ▸ hu
  obtain ⟨u, rfl⟩ := isUnit_of_map (Φ.D.coord (Φ.ch l) W hW (h.trans (Φ.le l))) hu'
  have hle : Φ.D.q.left ⁻¹ᵁ W ≤ Φ.D.q.left ⁻¹ᵁ V ⊓ (Φ.H 1).U l :=
    le_inf (Φ.D.q.left.preimage_mono hWV) (Φ.D.q.left.preimage_mono h)
  have e := congrArg (resG _ hle) (hr l)
  rw [map_mul, rr, rr, rr] at e
  have e' : (Φ.D.q.left.app W).hom c * mono Φ.D (Φ.ch l) W (h.trans (Φ.le l)) (Multiplicative.ofAdd α) =
      resG _ (Φ.D.q.left.preimage_mono hWV) r * (Φ.D.q.left.app W).hom u :=
    hc.symm.trans (e.trans (congrArg _ hc₀))
  refine ⟨c * ↑u⁻¹, ?_, ?_⟩
  · rw [map_mul, mul_right_comm, e', _root_.mul_assoc, ← map_mul, Units.mul_inv, map_one, _root_.mul_one]
  · have hv := GlobalTheory.SecRatio.isUnit_res φ l
      (inf_le_right : Φ.D.q.left ⁻¹ᵁ W ⊓ Out.nonzeroLocus φ ≤ _)
      (inf_le_left.trans (Φ.D.q.left.preimage_mono h))
    have e₂ := congrArg (resG _ (inf_le_left : Φ.D.q.left ⁻¹ᵁ W ⊓ Out.nonzeroLocus φ ≤ _)) hc
    have e₄ := (rr _ _ _).symm.trans (e₂.trans (map_mul _ _ _))
    have hv' := isUnit_of_mul_isUnit_left (e₄ ▸ hv)
    have e₃ := Φ.G.left.basicOpen_of_isUnit hv'
    rw [Scheme.basicOpen_mul, Φ.E.B.left.basicOpen_of_isUnit (Units.isUnit _),
      inf_eq_left.2 (Φ.E.B.left.basicOpen_le c), Scheme.preimage_basicOpen, ← e₃]
    erw [Scheme.basicOpen_res]
    exact inf_le_right
end GlobalTheory.ZH.WtGen
