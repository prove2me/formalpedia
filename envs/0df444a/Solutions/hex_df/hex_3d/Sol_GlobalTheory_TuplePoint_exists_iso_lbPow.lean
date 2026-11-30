-- Prove2me | solution 1 for GlobalTheory.TuplePoint.exists_iso_lbPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:03:07.533917+00:00
-- url     : https://prove2.me/submissions/42abf831-1339-450e-9cb7-a6fb5cd6fcca

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Theorems.hex_e9.hex_3b.Thm_GlobalTheory_TuplePoint_ext_of_dense
import Theorems.hex_bc.hex_ec.Thm_GlobalTheory_TuplePoint_point_str
import Theorems.hex_0d.hex_b9.Thm_GlobalTheory_TuplePoint_le_point_preimage_iff
import Theorems.hex_01.hex_61.Thm_GlobalTheory_TuplePoint_valR_point_ratio
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_TuplePoint_valR_res_unit
import Theorems.hex_8c.hex_10.Thm_GlobalTheory_TuplePoint_valR_pullU
import Theorems.hex_12.hex_2a.Thm_GlobalTheory_TuplePoint_valR_mul_unit
import Theorems.hex_ce.hex_65.Thm_GlobalTheory_TuplePoint_valR_inv_unit
import Theorems.hex_f5.hex_a9.Thm_GlobalTheory_TuplePoint_valR_linComb_g
import Theorems.hex_4f.hex_47.Thm_GlobalTheory_TuplePoint_valR_pullback_twistingSheaf_transition
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_62.hex_bb.Thm_GlobalTheory_ProjSpace_resG_ratioOn
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


attribute [reassoc] GlobalTheory.TuplePoint.point_str

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG valR lbPow LBIso)
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open GlobalTheory.QCoh.Qcqs GlobalTheory.ProjSpace GlobalTheory.Points
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TuplePoint
variable {L : Type} [Field L] {X Y : Scheme.{0}}
variable {o : Type} [CommRing o] [Algebra o L]
variable {r M : ℕ}
variable {t : Fin (r + 1) → L} {ht : t ≠ 0}
namespace GlobalTheory.TuplePoint
theorem _root_.solution [IsReduced X] {η : Sp L ⟶ X} [IsDominant η] {π : X ⟶ PSpace o r}
    (hπ : η ≫ π = point o t ht) {z : Fin (M + 1) → L} {hz : z ≠ 0} {φ : X ⟶ PSpace o M}
    (hφ : η ≫ φ = point o z hz) {e : ℕ} (c : Fin (r + 1) → Fin (M + 1))
    (hc : ∀ j, z (c j) = t j ^ e) (hle : ∀ j, π ⁻¹ᵁ chart o r j ≤ φ ⁻¹ᵁ chart o M (c j)) :
    ∃ w : LB.Iso (lbPow ((O1 o r).pull π) e) ((O1 o M).pull φ), w.IsGen ∧
      ∀ (k : PUnit → Fin (M + 1)) (j : PUnit → PUnit → Fin (r + 1)),
        ⊤ ≤ η ⁻¹ᵁ (((O1 o M).pull φ).U k ⊓ (lbPow ((O1 o r).pull π) e).U j) →
        valR η _ (w.s (k, j)).val = t (j PUnit.unit PUnit.unit) ^ e / z (k PUnit.unit) := by
  have hsub : ∀ (k : PUnit → Fin (M + 1)) (j : PUnit → PUnit → Fin (r + 1)),
      ((O1 o M).pull φ).U k ⊓ (lbPow ((O1 o r).pull π) e).U j ≤
        φ ⁻¹ᵁ (chart o M (k PUnit.unit) ⊓ chart o M (c (j PUnit.unit PUnit.unit))) := by
    intro k j
    show _ ≤ φ ⁻¹ᵁ chart o M (k PUnit.unit) ⊓ φ ⁻¹ᵁ chart o M (c (j PUnit.unit PUnit.unit))
    apply le_inf
    · exact inf_le_left.trans (LB.wchart_le (O1 o M) (fun _ => φ) k PUnit.unit)
    · exact inf_le_right.trans ((LB.wchart_le ((O1 o r).pull π) (fun _ => 𝟙 X) j PUnit.unit).trans
        ((LB.wchart_le (O1 o r) (fun _ => π) (j PUnit.unit) PUnit.unit).trans (hle _)))
  have key : ∀ (k : PUnit → Fin (M + 1)) (jj : PUnit → PUnit → Fin (r + 1)) (V : X.Opens)
      (hV : ⊤ ≤ η ⁻¹ᵁ V)
      (e1 : V ≤ φ ⁻¹ᵁ (chart o M (k PUnit.unit) ⊓ chart o M (c (jj PUnit.unit PUnit.unit)))),
      valR η V (res e1 (pullU φ _ (ratioUnit _ (k PUnit.unit) (c (jj PUnit.unit PUnit.unit))
        inf_le_left inf_le_right))).val = t (jj PUnit.unit PUnit.unit) ^ e / z (k PUnit.unit) := by
    intro k jj V hV e1
    have hU' : ⊤ ≤ (η ≫ φ) ⁻¹ᵁ (chart o M (k PUnit.unit) ⊓ chart o M (c (jj PUnit.unit PUnit.unit))) :=
      le_preimage_comp η φ e1 hV
    have hk : z (k PUnit.unit) ≠ 0 := by
      have hh := le_preimage_mono (η ≫ φ) inf_le_left hU'
      rw [hφ, le_point_preimage_iff] at hh
      exact hh
    rw [valR_res_unit η e1 hV, valR_pullU, val_ratioUnit, ← resG_ratioOn (hi := le_rfl) inf_le_left,
      valR_res (η ≫ φ) inf_le_left hU', hφ, valR_point_ratio hk, hc]
  refine ⟨{ s := fun i => res (hsub i.1 i.2) (pullU φ _ (ratioUnit _ (i.1 PUnit.unit)
    (c (i.2 PUnit.unit PUnit.unit)) inf_le_left inf_le_right)) }, ?_, ?_⟩
  · intro i j
    apply Units.ext
    dsimp only [LB.div]
    apply ext_of_dense η
    intro h
    have hM : ⊤ ≤ η ⁻¹ᵁ (((O1 o M).pull φ).U i.1 ⊓ ((O1 o M).pull φ).U j.1) :=
      le_preimage_mono η (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)) h
    have hL : ⊤ ≤ η ⁻¹ᵁ ((lbPow ((O1 o r).pull π) e).U i.2 ⊓ (lbPow ((O1 o r).pull π) e).U j.2) :=
      le_preimage_mono η (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) h
    have hL' : ⊤ ≤ η ⁻¹ᵁ (((O1 o r).pull π).U (i.2 PUnit.unit) ⊓ ((O1 o r).pull π).U (j.2 PUnit.unit)) :=
      le_preimage_mono η (inf_le_inf (LB.wchart_le ((O1 o r).pull π) (fun _ => 𝟙 X) i.2 PUnit.unit)
        (LB.wchart_le ((O1 o r).pull π) (fun _ => 𝟙 X) j.2 PUnit.unit)) hL
    have hg := valR_linComb_g η ((O1 o r).pull π) (𝟙 X) (e : ℤ) i.2 j.2 hL
    rw [Category.comp_id, valR_pullback_twistingSheaf_transition hπ _ _ hL', zpow_natCast] at hg
    have hgM := valR_pullback_twistingSheaf_transition hφ i.1 j.1 hM
    have hzj : z (j.1 PUnit.unit) ≠ 0 := by
      have hh := le_preimage_comp η φ (LB.wchart_le (O1 o M) (fun _ => φ) j.1 PUnit.unit)
        (le_preimage_mono η inf_le_right hM)
      rw [hφ] at hh
      exact (le_point_preimage_iff _).mp hh
    have htj : ∀ q : PUnit → PUnit → Fin (r + 1), ⊤ ≤ η ⁻¹ᵁ ((O1 o r).pull π).U (q PUnit.unit) →
        t (q PUnit.unit PUnit.unit) ≠ 0 := fun q hq => by
      have hh := le_preimage_comp η π (LB.wchart_le (O1 o r) (fun _ => π) (q PUnit.unit) PUnit.unit) hq
      rw [hπ] at hh
      exact (le_point_preimage_iff _).mp hh
    have ht1 := htj i.2 (le_preimage_mono η inf_le_left hL')
    have ht2 := htj j.2 (le_preimage_mono η inf_le_right hL')
    erw [valR_mul_unit η h, valR_mul_unit η h, valR_inv_unit η h,
      valR_res_unit η _ h, valR_res_unit η _ h, valR_res_unit η _ h, valR_res_unit η _ h,
      key _ _ _ (le_preimage_mono η inf_le_left h), key _ _ _ (le_preimage_mono η inf_le_right h)]
    erw [hg, hgM]
    have hzi : z (i.1 PUnit.unit) ≠ 0 := by
      have hh := le_preimage_comp η φ (LB.wchart_le (O1 o M) (fun _ => φ) i.1 PUnit.unit)
        (le_preimage_mono η inf_le_left hM)
      rw [hφ] at hh
      exact (le_point_preimage_iff _).mp hh
    rw [div_pow, inv_div]
    field_simp
  · exact fun k j h => key k j _ h (hsub k j)
end GlobalTheory.TuplePoint
