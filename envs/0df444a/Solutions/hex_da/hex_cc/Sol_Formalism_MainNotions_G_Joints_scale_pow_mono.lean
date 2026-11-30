-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.scale_pow_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:36:26.926082+00:00
-- url     : https://prove2.me/submissions/21075414-17d4-4e45-86aa-29abe9b9f3c0

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G Formalism.BasicNotions
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {O Kf X : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup X] [Module Kf X]
    [Module O X] [IsScalarTower O Kf X] (vp : O) (hvp : algebraMap O Kf vp ≠ 0) (N : Submodule O X) {a b : ℤ}
    (hab : b ≤ a) {x : X} (hx : x ∈ scale ((algebraMap O Kf vp) ^ a) N) :
    x ∈ scale ((algebraMap O Kf vp) ^ b) N := by
  rw [scale, Submodule.mem_map] at hx ⊢
  obtain ⟨n, hn, rfl⟩ := hx
  refine ⟨(vp ^ (a - b).toNat) • n, N.smul_mem _ hn, ?_⟩
  show (algebraMap O Kf vp ^ b) • (vp ^ (a - b).toNat • n) = (algebraMap O Kf vp ^ a) • n
  rw [← algebraMap_smul Kf (vp ^ (a - b).toNat) n, smul_smul, map_pow, ← zpow_natCast,
    ← zpow_add₀ hvp, Int.toNat_of_nonneg (sub_nonneg.mpr hab), add_sub_cancel]
end Formalism.MainNotions.G.Joints
