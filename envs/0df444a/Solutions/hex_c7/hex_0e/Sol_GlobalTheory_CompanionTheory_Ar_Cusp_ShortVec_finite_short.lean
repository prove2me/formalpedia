-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec.finite_short
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:11:16.210065+00:00
-- url     : https://prove2.me/submissions/c8ca67c3-e6b1-49ef-bef0-cefdd94d026c

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_97.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAttainedWithBounds
import Theorems.hex_fb.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_abs_form_le
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {L : Type} [AddCommGroup L]
  (p : L →+ V) (f : L →ₗ[ℤ] L →ₗ[ℤ] ℤ)
include p
namespace GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
theorem _root_.solution [Module.Free ℤ L] [Module.Finite ℤ L]
    (him : ∀ x y, ((f x y : ℤ) : ℝ) = (inner ℂ (p y) (p x)).im) (hu : Function.Surjective f) (T : ℝ) :
    {x : L | ‖p x‖ < T}.Finite := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  have hc : ∀ i, ∃ c, f c = b.coord i := fun i => hu _
  choose c hc using hc
  let C : Module.Free.ChooseBasisIndex ℤ L → ℤ := fun i => ⌈‖p (c i)‖ * |T|⌉
  have hfin : (Set.Icc (fun i => -C i) C : Set (Module.Free.ChooseBasisIndex ℤ L → ℤ)).Finite :=
    Set.finite_Icc _ _
  refine (Set.Finite.preimage (f := fun x i => b.repr x i) ?_ hfin).subset ?_
  · intro x _ y _ h
    exact b.repr.injective (Finsupp.ext (congrFun h))
  · intro x hx
    have hx' : ‖p x‖ < T := hx
    have key : ∀ i, |((b.repr x i : ℤ) : ℝ)| ≤ C i := by
      intro i
      have h1 := abs_form_le p f him (c i) x
      rw [hc i] at h1
      have h2 : ‖p (c i)‖ * ‖p x‖ ≤ ‖p (c i)‖ * |T| :=
        mul_le_mul_of_nonneg_left (hx'.le.trans (le_abs_self T)) (norm_nonneg _)
      have h3 : ‖p (c i)‖ * |T| ≤ C i := Int.le_ceil _
      have h4 : b.coord i x = b.repr x i := rfl
      rw [h4] at h1
      exact h1.trans (h2.trans h3)
    constructor
    · intro i
      have := (abs_le.mp (key i)).1
      have h5 : ((-C i : ℤ) : ℝ) ≤ ((b.repr x i : ℤ) : ℝ) := by push_cast; exact this
      exact_mod_cast h5
    · intro i
      have := (abs_le.mp (key i)).2
      exact_mod_cast this
end GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
