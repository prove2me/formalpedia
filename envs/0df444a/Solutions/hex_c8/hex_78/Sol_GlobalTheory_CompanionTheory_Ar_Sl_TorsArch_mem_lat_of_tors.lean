-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsArch.mem_lat_of_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:55:30.216374+00:00
-- url     : https://prove2.me/submissions/df4f2de3-f8c1-4c55-8baa-db9f70b79021

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
import Theorems.hex_68.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_left_pow
import Theorems.hex_cc.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_ex_zero
import Theorems.hex_6e.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_pt_nsmul
import Theorems.hex_7a.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_pt_zero
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ}
  (a : ArchFrame P z g)
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
theorem _root_.solution (y : Over.mk z ⟶ G) (w : Fin g → ℂ) (N : ℕ) (hy : y.left = a.pt w) (hN : y ^ N = 1) :
    N • w ∈ a.u.Λ := by
  refine (a.u.ker _).1 (Over.OverMorphism.ext (a.cart.1.hom_ext ?_ ?_))
  · have e1 : (a.u.ex (N • w)).left ≫ a.φ = a.pt (N • w) := rfl
    have e2 : (1 : 𝟙_ (Over (Sp ℂ)) ⟶ a.A).left ≫ a.φ = a.pt 0 := by
      rw [ArchFrame.pt, ex_zero]
    rw [e1, e2, pt_nsmul, ← hy, left_pow, hN, pt_zero]
  · rw [Over.w, Over.w]
end GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
