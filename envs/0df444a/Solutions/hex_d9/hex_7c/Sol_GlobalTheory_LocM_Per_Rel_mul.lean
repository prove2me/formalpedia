-- Prove2me | solution 1 for GlobalTheory.LocM.Per.Rel.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:26:34.683305+00:00
-- url     : https://prove2.me/submissions/663120c3-4c9c-4ffc-ab7f-01769b996f12

import Mathlib
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SubsingletonOfLeOne
import Definitions.hex_63.hex_52.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_KerMemAbLocus
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5e.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUnitOfNorm
import Theorems.hex_b2.hex_d6.Thm_GlobalTheory_LocM_Per_jK_mem
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_c7.hex_25.Thm_GlobalTheory_LN_GenericPoint_jK_mem
import Theorems.hex_46.hex_3d.Thm_GlobalTheory_PsiInPull_jK_mem
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_19.hex_73.Thm_GlobalTheory_TauPull_jK_mem
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Per
variable {R V : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V]
variable {g : R →+* V}
namespace GlobalTheory.LocM.Per
namespace Rel
theorem _root_.solution {x x' y y'} (h : Rel g x y) (h' : Rel g x' y') : Rel g (x * x') (y * y') := by
  obtain ⟨U, a, hU, rfl, rfl⟩ := h
  obtain ⟨U', a', hU', rfl, rfl⟩ := h'
  have hm : spMap g (gen V) ∈ U ⊓ U' := ⟨hU, hU'⟩
  refine ⟨U ⊓ U', res inf_le_left a * res inf_le_right a', hm, ?_, ?_⟩
  · rw [map_mul, gm_res _ _ _ (jK_mem hm), gm_res _ _ _ (jK_mem hm)]
  · rw [map_mul, gm_res _ _ _ hm, gm_res _ _ _ hm]
end Rel
end GlobalTheory.LocM.Per
