-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Origin.plane_isPeriodAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:52:49.262522+00:00
-- url     : https://prove2.me/submissions/dd714634-b955-4820-8e59-342d8f331b90

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {II : IntersectionSystem} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
  [Algebra ℚ Ω] {W : CMType H → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
open GlobalTheory.CompanionTheory.Ar.Origin
open GroundTheory.Heights₂.Heights.NineStatements
open Line GaussianInt
variable (II) (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
namespace GlobalTheory.CompanionTheory.Ar.Origin
theorem _root_.solution (w : (Σ _ : Unit, Fin 2) → ℂ) :
    IsPeriodAt (planeData II hII) w planePer (Matrix.diagonal fun _ => (1 / 2 : ℂ))
      fun a => Matrix.diagonal ![toComplex a, star (toComplex a)] := by
  refine ⟨fun a v => ?_, fun v => ?_, fun v v' => ?_, fun _ x => ![x 0, 0], fun _ x => ⟨fun a => ?_, fun x' hx' => ?_⟩,
    fun _ v v' => ?_⟩
  · ext k; fin_cases k <;> simp [planePer, Matrix.mulVec_diagonal] <;> ring
  · show Complex.normSq (toComplex v.1) + Complex.normSq (toComplex v.2) = _
    simp [planePer, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Complex.normSq_apply]
    ring
  · show (((-planeForm) v v' : ℤ) : ℝ) = _
    have hr : ∀ x : GaussianInt, ((x.re : ℤ) : ℝ) = (toComplex x).re := fun x => by rw [toComplex_def₂]
    have hi : ∀ x : GaussianInt, ((x.im : ℤ) : ℝ) = (toComplex x).im := fun x => by rw [toComplex_def₂]
    rw [LinearMap.neg_apply, LinearMap.neg_apply, planeForm_apply]
    push_cast
    rw [hr, hr, hr, hr, hi, hi, hi, hi]
    simp only [planePer]
    generalize toComplex v.1 = a; generalize toComplex v.2 = b
    generalize toComplex v'.1 = a'; generalize toComplex v'.2 = b'
    simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
    ring
  · ext k; fin_cases k <;> simp [planeData, Matrix.mulVec_diagonal]
  · have h := congrFun (hx' ⟨0, 1⟩) 1
    have h1 : x' 1 = 0 := by
      simp [planeData, Matrix.mulVec_diagonal, toComplex_def₂, Complex.ext_iff] at h
      rcases h with h | h
      · norm_num at h
      · exact Complex.ext h.1 h.2
    simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, h1]
  · show ∑ _c : Fin 1, star ((1 + Complex.I) * planeLie v) * ((1 + Complex.I) * planeLie v') = _
    simp [planePer, planeLie, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
    ring_nf
    simp
    ring
end GlobalTheory.CompanionTheory.Ar.Origin
