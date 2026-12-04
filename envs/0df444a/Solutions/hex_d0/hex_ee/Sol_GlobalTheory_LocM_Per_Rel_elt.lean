-- Prove2me | solution 1 for GlobalTheory.LocM.Per.Rel.elt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:26:43.976482+00:00
-- url     : https://prove2.me/submissions/c279e08f-4c7c-4072-9bc2-16596f2c091b

import Mathlib
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SubsingletonOfLeOne
import Definitions.hex_63.hex_52.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_KerMemAbLocus
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5e.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUnitOfNorm
import Theorems.hex_b2.hex_d6.Thm_GlobalTheory_LocM_Per_jK_mem
import Theorems.hex_7c.hex_d1.Thm_GlobalTheory_LocM_Per_toStk_map
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_af.hex_32.Thm_GlobalTheory_BetaAdd_toOpen_top
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_c7.hex_25.Thm_GlobalTheory_LN_GenericPoint_jK_mem
import Theorems.hex_c7.hex_a9.Thm_GlobalTheory_PelCoordPull_toOpen_top
import Theorems.hex_46.hex_3d.Thm_GlobalTheory_PsiInPull_jK_mem
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_19.hex_73.Thm_GlobalTheory_TauPull_jK_mem
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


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
theorem _root_.solution {r : R} (hr : g r ≠ 0) {x y} (hx : x.val = gs (jK R) (gen _) ⊤ (DegPre.toOpen (R := R) ⊤ r))
    (hy : y.val = toStk V (g r)) : Rel g x y := by
  have hm : spMap g (gen V) ∈ (Sp R).basicOpen (DegPre.toOpen (R := R) ⊤ r) := by
    rw [BetaAdd.toOpen_top, basicOpen_eq_of_affine]
    exact hr
  rw [toStk_map] at hy
  generalize DegPre.toOpen (R := R) ⊤ r = s at hm hx hy
  obtain ⟨a, ha⟩ : IsUnit (((Sp R).presheaf.map (homOfLE ((Sp R).basicOpen_le s)).op).hom s) :=
    (Sp R).toRingedSpace.isUnit_res_basicOpen s
  refine ⟨(Sp R).basicOpen s, a, hm, Units.ext ?_, Units.ext ?_⟩
  · rw [hx, ← gs_unit _ _ _ (jK_mem hm), ha, gs_res _ _ _ (jK_mem hm)]
  · rw [hy, ← gs_unit _ _ _ hm, ha, gs_res _ _ _ hm]
end Rel
end GlobalTheory.LocM.Per
