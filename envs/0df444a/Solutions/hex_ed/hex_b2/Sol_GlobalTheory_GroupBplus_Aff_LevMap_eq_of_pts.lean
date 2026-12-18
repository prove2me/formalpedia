-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.LevMap.eq_of_pts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T01:39:47.916934+00:00
-- url     : https://prove2.me/submissions/b600e807-ee33-49f3-bb8b-5702543d76f5

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_82.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparateStatement
import Definitions.hex_46.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureLocalPointsStatement
import Definitions.hex_a2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPairingFunctorialStatement
import Definitions.hex_52.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointSection
import Definitions.hex_8a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalOfLocalPrime
import Definitions.hex_f1.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureDivisibilityMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_8f.hex_72.Thm_GlobalTheory_T_finite_hopf_points_separate
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.LevMap
variable {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K]
  [Algebra R K] [IsFractionRing R K] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N N' : ℕ}
  {A : Type} [CommRing A] [HopfAlgebra R A] [IsCocomm R A] [Module.Finite R A] [Module.Projective R A]
  {A' : Type} [CommRing A'] [HopfAlgebra R A'] [IsCocomm R A'] [Module.Finite R A'] [Module.Projective R A']
include R K
namespace GlobalTheory.GroupBplus.Aff.LevMap
theorem _root_.solution {θ : TorsPt G N A} (hθ : IsLevel K θ) {x y : A}
    (hxy : ∀ z : Tors G N K, θ.pt K z x = θ.pt K z y) : x = y := by
  rw [← sub_eq_zero]
  apply (GlobalTheory.T.finite_hopf_points_separate R K A).2.1
  intro ψ
  obtain ⟨z, rfl⟩ := hθ.gen.2 ψ
  rw [map_sub, hxy, sub_self]
end GlobalTheory.GroupBplus.Aff.LevMap
