-- Prove2me | solution 1 for GlobalTheory.T.level_structure_torsion_points_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:34:59.190691+00:00
-- url     : https://prove2.me/submissions/da0b3533-72b4-4f0b-9ec2-0e2b3f54447a

import Mathlib
import Definitions.hex_0e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureTorsionPointsBijective
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_00.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureTorsionPointsBijectiveStatement
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ab.hex_9f.Thm_GlobalTheory_GroupBplus_Aff_LevBij_level_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (N : ℕ) (A : Type) [CommRing A] [HopfAlgebra R A] [Module.Finite R A] (θ : TorsPt G N A), IsLevel K θ → ∀ (B : Type) [CommRing B] [Algebra R B] [Algebra K B] [IsScalarTower R K B], Function.Bijective (θ.pt B) := by
  first | exact @GlobalTheory.GroupBplus.Aff.LevBij.level_bijective | exact GlobalTheory.GroupBplus.Aff.LevBij.level_bijective | (intros; apply GlobalTheory.GroupBplus.Aff.LevBij.level_bijective <;> assumption)
end _root_.GlobalTheory.T
