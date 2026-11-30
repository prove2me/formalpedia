-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeExt.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:42:51.031035+00:00
-- url     : https://prove2.me/submissions/772f1e63-317d-4f25-a0e7-818518e0524a

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_c8.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUniqueStatement
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfSumEmbeddingSmul
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_a2.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductOnSpan
import Theorems.hex_ff.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_HodgeExt_exists_linear_compare
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_HodgeExt_lft_unique
import Theorems.hex_5f.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_HodgeExt_isTangent_lft
import Theorems.hex_8c.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_HodgeExt_exists_map
import Theorems.hex_1d.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_exists_linear_compare
import Theorems.hex_d3.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_exists_map
import Theorems.hex_30.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_isTangent_lft
import Theorems.hex_76.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_lft_unique
import Theorems.hex_04.hex_b6.Thm_GlobalTheory_HomLinear_isDiff_comp
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeExt
open GlobalTheory.TangentOrigin
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {z : Sp ℂ ⟶ X}
  {A : Over (Sp ℂ)} [GrpObj A] {φ : A.left ⟶ G.left}
variable {L₀ : LB A.left} {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.HodgeExt
theorem _root_.solution (h : IsGrpPullback A G z φ) (u₀ : HolUnif A L₀ g) {v : epsAt z ⟶ G} (hv : IsTanAt G z v)
    {A' : Over (Sp ℂ)} [GrpObj A'] {φ' : A'.left ⟶ G.left} (h' : IsGrpPullback A' G z φ') {L' : LB A'.left}
    {g' : ℕ} (u : HolUnif A' L' g') {v' : epsR ℂ ⟶ A'} (e : v'.left ≫ φ' = v.left) {α : Fin g' → ℂ}
    (d : u.IsDiff α v') : ∃ a, u₀.IsDiff a (lft h v) := by
  obtain ⟨f, _, hf⟩ := exists_map h h'
  obtain ⟨F, hF⟩ := exists_linear_compare u₀ u f
  have ht : IsTangent v' := by
    rw [lft_unique h' e]
    exact isTangent_lft h' hv
  have e' : v' ≫ f = lft h v := lft_unique h (by rw [Over.comp_left, Category.assoc, hf, e])
  exact ⟨F α, e' ▸ GlobalTheory.HomLinear.isDiff_comp u u₀ f F hF ht d⟩
end GlobalTheory.CompanionTheory.Ar.HodgeExt
