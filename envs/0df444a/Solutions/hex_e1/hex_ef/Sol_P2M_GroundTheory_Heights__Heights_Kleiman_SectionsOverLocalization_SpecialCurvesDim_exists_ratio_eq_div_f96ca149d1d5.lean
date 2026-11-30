-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_ratio_eq_div_f96ca149d1d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:12:40.177143+00:00
-- url     : https://prove2.me/submissions/d671fee7-a280-4cad-9626-b87b5d2163e2

import Mathlib
import Definitions.hex_00.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailLast
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
import Definitions.hex_08.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesDim
import Theorems.hex_7b.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_mul_eq_of_mem_locIn_393235036586
import Theorems.hex_c6.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_mul_ne_one_of_mem_3f68fca484b0
import Theorems.hex_d2.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_mem_locIn_3ffe8b502a2a
import Theorems.hex_bb.hex_64.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_inv_mem_locIn_5b9cbc842447
import Theorems.hex_a4.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_eval__ratio_eq_zero_ebbd8b911bb1
import Theorems.hex_92.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_mul_pow_eq_aeval_4813c33131f2
import Theorems.hex_ac.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_eval__mem_adjoin_6d60fdfce091
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra O Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
theorem _root_.solution (y : (Σ k, ι k) → Ω) (k₀ : K) (hy : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase O y k₀)
    (W : Ideal (NumbersDVR.MRing ι (IsLocalRing.ResidueField O))) [W.IsPrime]
    (hW : NumbersDVR.specialIdeal (mIdealOver O y) ≤ W) (c : ∀ k, ι k)
    (hyc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hwc : ∀ k, ModelGenericPoint.genPt W ⟨k, c k⟩ ≠ 0) (p : Σ k, ι k) :
    ∃ a b : FractionRing (NumbersDVR.MRing ι (IsLocalRing.ResidueField O) ⧸ W),
      a ∈ Algebra.adjoin (IsLocalRing.ResidueField O)
        (Set.range fun l : ι k₀ => ModelGenericPoint.genPt W ⟨k₀, l⟩ / ModelGenericPoint.genPt W ⟨k₀, c k₀⟩) ∧
      b ∈ Algebra.adjoin (IsLocalRing.ResidueField O)
        (Set.range fun l : ι k₀ => ModelGenericPoint.genPt W ⟨k₀, l⟩ / ModelGenericPoint.genPt W ⟨k₀, c k₀⟩) ∧
      b ≠ 0 ∧ ModelGenericPoint.genPt W p / ModelGenericPoint.genPt W ⟨p.1, c p.1⟩ * b = a := by
  classical
  set w := ModelGenericPoint.genPt W
  set u : (Σ k, ι k) → Ω := fun p => y p / y ⟨p.1, c p.1⟩ with hu_def
  set χ : O →+* FractionRing (NumbersDVR.MRing ι (IsLocalRing.ResidueField O) ⧸ W) :=
    (algebraMap (IsLocalRing.ResidueField O) _).comp (IsLocalRing.residue O)
  set r := fun p : Σ k, ι k => w p / w ⟨p.1, c p.1⟩
  set A := chartRingOver O y c
  have hA : A = (aeval u).range := Algebra.adjoin_range_eq_range_aeval O u
  have hA' : ∀ f, aeval u f ∈ A := fun f => by rw [hA]; exact ⟨f, rfl⟩
  let ev : MvPolynomial (Σ k, ι k) O →+* A := ((aeval u).codRestrict A hA').toRingHom
  have hev : ∀ f, (ev f : Ω) = aeval u f := fun f => rfl
  have hsurj : Function.Surjective ev := by
    rintro ⟨a, ha⟩
    rw [hA] at ha
    obtain ⟨f, rfl⟩ := ha
    exact ⟨f, rfl⟩
  have hker : RingHom.ker ev ≤ RingHom.ker (eval₂Hom χ r) := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    have h0 : aeval u f = 0 := by rw [← hev, hf]; rfl
    exact eval₂_ratio_eq_zero y W hW c hyc hwc h0
  have hker' : ∀ a ∈ RingHom.ker ev, eval₂Hom χ r a = 0 := fun a ha => hker ha
  let φ : A →+* FractionRing (NumbersDVR.MRing ι (IsLocalRing.ResidueField O) ⧸ W) :=
    (Ideal.Quotient.lift _ (eval₂Hom χ r) hker').comp (RingHom.quotientKerEquivOfSurjective hsurj).symm.toRingHom
  have hφ : ∀ f, φ (ev f) = eval₂ χ r f := by
    intro f
    have : (RingHom.quotientKerEquivOfSurjective hsurj).symm (ev f) = Ideal.Quotient.mk _ f := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    show Ideal.Quotient.lift _ (eval₂Hom χ r) hker' ((RingHom.quotientKerEquivOfSurjective hsurj).symm (ev f)) = _
    rw [this, Ideal.Quotient.lift_mk, coe_eval₂Hom]
  have hP : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hz : IndefiniteRowSideFullHecke.Kleiman2.locIn A (RingHom.ker φ) ∈ IndefiniteRowSideFullHecke.Kleiman2.modelPts O y := ⟨c, hyc, _, hP, rfl⟩
  rw [hy.2] at hz
  obtain ⟨j, hj, q, hq, hzq⟩ := hz
  have hxj : y ⟨k₀, j ()⟩ ≠ 0 := hj ()
  set h : Ω := y ⟨k₀, j ()⟩ / y ⟨k₀, c k₀⟩ with hh
  have hh0 : h ≠ 0 := div_ne_zero hxj (hyc k₀)

  have hup : u p ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) j) q := by
    rw [← hzq]
    exact mem_locIn A _ (Algebra.subset_adjoin ⟨p, rfl⟩)
  obtain ⟨a, b, hb, hab⟩ := exists_mul_eq_of_mem_locIn (chartRingOver O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) j) q hup
  have hb0 : (b : Ω) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact q.zero_mem)
  obtain ⟨Da, ga, hga⟩ := exists_mul_pow_eq_aeval (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀) j (c k₀) hxj a.2
  obtain ⟨Db, gb, hgb⟩ := exists_mul_pow_eq_aeval (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀) j (c k₀) hxj b.2
  set ρ : ι k₀ → Σ k, ι k := fun l => ⟨k₀, l⟩
  have hren : ∀ g : MvPolynomial (ι k₀) O, aeval u (rename ρ g) =
      aeval (fun l => IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ l / IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ (c k₀)) g := by
    intro g
    rw [aeval_rename]
    rfl
  have hφren : ∀ g : MvPolynomial (ι k₀) O, φ (ev (rename ρ g)) ∈ Algebra.adjoin (IsLocalRing.ResidueField O)
      (Set.range fun l : ι k₀ => w ⟨k₀, l⟩ / w ⟨k₀, c k₀⟩) := by
    intro g
    rw [hφ, eval₂_rename]
    exact eval₂_mem_adjoin _ g
  set Ga := rename ρ (ga * X (j ()) ^ Db)
  set Gb := rename ρ (gb * X (j ()) ^ Da)
  have hGa : (ev Ga : Ω) = a * h ^ (Da + Db) := by
    rw [hev, hren, map_mul, map_pow, aeval_X, ← hga, pow_add]
    simp only [IndefiniteRowSideFullHecke.Kleiman2.blockVec, hh]
    ring
  have hGb : (ev Gb : Ω) = b * h ^ (Da + Db) := by
    rw [hev, hren, map_mul, map_pow, aeval_X, ← hgb, pow_add]
    simp only [IndefiniteRowSideFullHecke.Kleiman2.blockVec, hh]
    ring
  refine ⟨φ (ev Ga), φ (ev Gb), hφren _, hφren _, ?_, ?_⟩
  ·
    intro h0
    have hmem : ev Gb ∈ RingHom.ker φ := h0
    have hinv : (b : Ω)⁻¹ * h⁻¹ ^ (Da + Db) ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A (RingHom.ker φ) := by
      rw [hzq]
      refine Subring.mul_mem _ (inv_mem_locIn (chartRingOver O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) j) q hb) (Subring.pow_mem _ (mem_locIn (chartRingOver O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) j) q ?_) _)
      refine Algebra.subset_adjoin ⟨⟨(), c k₀⟩, ?_⟩
      simp only [IndefiniteRowSideFullHecke.Kleiman2.oneBlock, IndefiniteRowSideFullHecke.Kleiman2.blockVec, hh, inv_div]
    apply mul_ne_one_of_mem A _ hmem hinv
    rw [hGb, inv_pow, mul_mul_mul_comm, mul_inv_cancel₀ hb0, mul_inv_cancel₀ (pow_ne_zero _ hh0), one_mul]
  · have hrel : ev (X p) * ev Gb = ev Ga := by
      apply Subtype.ext
      push_cast
      rw [hGa, hGb, hev, aeval_X, ← hab]
      ring
    have := congrArg φ hrel
    rw [map_mul, hφ, eval₂_X] at this
    exact this
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
