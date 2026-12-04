-- Prove2me | solution 1 for GlobalTheory.SpecTangent.exists_coords_tan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:29:54.840753+00:00
-- url     : https://prove2.me/submissions/2bec28c4-335c-43e7-967d-c9f1884dc328

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_7a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFormalConvergence
import Definitions.hex_70.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SvalEqSumOfHasVal
import Definitions.hex_3b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CoordsDetermineFamily
import Definitions.hex_2a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEvLePreimage
import Definitions.hex_eb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecScalOfIsPullSec
import Definitions.hex_e6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermMemConvLaurent
import Definitions.hex_a6.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyProjCoordsConvergentCoefficientsStatement
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueLiftCoordsLocalSubringStatement
import Definitions.hex_e8.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentConstantDirectionSpecialisesDeriv
import Theorems.hex_b0.hex_40.Thm_GlobalTheory_SpecTangent_exists_sec_fibre
import Theorems.hex_44.hex_fb.Thm_GlobalTheory_SpecTangent_exists_deriv_comb
import Theorems.hex_b7.hex_74.Thm_GlobalTheory_ArcPts_sval_eq_sum_of_hasVal
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.SpecTangent
open TrivSqZeroExt
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {S : Scheme.{0}}
  {A : AnArc (𝓞 E)} {t : SAB H S} {y : Sp ℂ⸨X⸩ ⟶ S} {Φ : GenPts A t y}
namespace GlobalTheory.SpecTangent
theorem _root_.solution {N : ℕ} [NeZero N] (C : Coords Φ N) {z₀ : A.V}
    {ν : Sp (DualNumber ℂ⸨X⸩) ⟶ pullback t.G.hom y} (hν : Φ.IsTan z₀ ν) :
    ∃ (T₁ : ℝ) (hT : C.T ≤ T₁) (d : Fin C.n → Conv.halfRing T₁)
      (ν' : Sp (DualNumber ℂ⸨X⸩) ⟶ (t.G.hom ⁻¹ᵁ C.U).toScheme), ν' ≫ (t.G.hom ⁻¹ᵁ C.U).ι = ν ≫ pullback.fst _ _ ∧
      (∀ j, ⊤ ≤ (ν ≫ pullback.fst _ _) ⁻¹ᵁ t.PP.L.U j → ∃ u : (DualNumber ℂ⸨X⸩)ˣ, ∀ i,
        valR ν' ((Out.powOver t.G t.PP.L C.U N).U (fun _ => j)) ((C.b i).f (fun _ => j)) =
          (inl (C.cf i 0 : ℂ⸨X⸩) + inr (d i : ℂ⸨X⸩)) * (u : DualNumber ℂ⸨X⸩)) ∧
      ∀ i w (hw : T₁ < w.im), Differentiable ℂ (fun v => Conv.ev C.T w (hT.trans_lt hw) (C.cf i v)) ∧
        Conv.ev T₁ w hw (d i) = fderiv ℂ (fun v => Conv.ev C.T w (hT.trans_lt hw) (C.cf i v)) 0 z₀ := by
  obtain ⟨T₀, h₀⟩ := exists_deriv_comb A
  choose n r α th F d hth hf hF hd hev using
    fun i => h₀ C.T (max C.T T₀) (le_max_left _ _) (le_max_right _ _) N (C.cf i) (C.comb i) z₀
  obtain ⟨h, e, hs⟩ := exists_sec_fibre (N := N) t.PP.isLB C.mem
  obtain ⟨h1, -, τ, hτ, hval⟩ := hν
  refine ⟨_, le_max_left _ _, d, ν ≫ h, by rw [Category.assoc, e], fun j hj => ⟨(hτ.1 j hj).unit ^ N, fun i => ?_⟩, hev⟩
  obtain ⟨s, hs⟩ := hs (C.b i)
  have hx : ∀ v, fib (Φ.x v) ≫ pullback.fst t.G.hom y = (Φ.x v).left := fun v => pullback.lift_fst _ _ _
  rw [hs _ ν j hj, sval_eq_sum_of_hasVal E H S A t y Φ N s (n i) (r i) (α i) (th i) (hth i) (fun v k hk => by
    rw [← hs _ _ k hk, ← hf]
    exact C.val i v _ k (by rw [Category.assoc, e, hx]) (hx v ▸ hk)) _ _ ν h1 j hj, hf, hd,
    Units.val_pow_eq_pow_val, IsUnit.unit_spec, inl_sum, inr_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hval N _ _ (hth i k) _ (hF i k) j hj, ← _root_.mul_assoc]
  congr 1
  ext1 <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
end GlobalTheory.SpecTangent
