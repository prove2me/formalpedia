-- Prove2me | solution 1 for GlobalTheory.LN.Model.ampFrames_constFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:07:15.740172+00:00
-- url     : https://prove2.me/submissions/90338c57-2f85-4b82-a9f5-aef151cd0836

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArcBaseExamples
import Theorems.hex_f9.hex_80.Thm_GlobalTheory_LN_Model_exists_ampFrames
import Theorems.hex_14.hex_b9.Thm_GlobalTheory_LN_Model_abLocus_eq_univ
import Theorems.hex_58.hex_52.Thm_GlobalTheory_LN_Frames_abLocus_eq_univ
import Theorems.hex_0e.hex_66.Thm_GlobalTheory_LN_Frames_exists_ampFrames
import Theorems.hex_60.hex_32.Thm_GlobalTheory_WeierstrassCurve_proper_flat_geometricallyIntegral_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LN GlobalTheory.LN.Model
variable {Z : Scheme.{0}} (G : Over Z) (A : LB Z) (N : ℕ)
namespace GlobalTheory.LN.Model
theorem _root_.solution (C : _root_.WeierstrassCurve ℤ) :
    (∃ F : AmpFrames (constFamily C) ((ProjSpace.O1 ℤ 1).pull (constFamily C).hom) N, F.A = ProjSpace.O1 ℤ 1 ∧ F.n = 1) ∧
      abLocus (constFamily C) = Set.univ := by
  obtain ⟨h₁, h₂, -, h₃, -⟩ := WeierstrassCurve.proper_flat_geometricallyIntegral_smooth C
  have : IsProper (constFamily C).hom := inferInstanceAs (IsProper (pullback.snd _ _))
  have : Flat (constFamily C).hom := inferInstanceAs (Flat (pullback.snd _ _))
  have : GeometricallyIntegral (constFamily C).hom := inferInstanceAs (GeometricallyIntegral (pullback.snd _ _))
  obtain ⟨F, a, b, -⟩ := exists_ampFrames (constFamily C) _ N (isAmple_projective_O_one ℤ 1)
  exact ⟨⟨F, a, b⟩, abLocus_eq_univ _⟩
end GlobalTheory.LN.Model
