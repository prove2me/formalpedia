-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GeneratorChange.h_comb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:41:35.00401+00:00
-- url     : https://prove2.me/submissions/28f0afc0-8a4e-4224-8fbb-a1733b76ab41

import Mathlib
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_a2.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocRealAtOrd
import Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
import Theorems.hex_b3.hex_21.Thm_Formalism_L2_SG_Pf_GeneratorChange_h_sum_left
import Theorems.hex_41.hex_67.Thm_Formalism_L2_SG_Pf_GeneratorChange_h_sum_right
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.GeneratorChange
open Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.L2.SG.Pf.AtPt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
theorem h_smul_right' (x y : V) (c : E) : H.h x (c • y) = M.L.cj c * H.h x y := by
  rw [H.h_herm (c • y) x, H.h_smul_left, map_mul, ← H.h_herm y x]
end Formalism.L2.SG.Pf.GeneratorChange
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GeneratorChange
open Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.L2.SG.Pf.AtPt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
theorem solution {ι : Type*} [Fintype ι] (a b : ι → E) (v : ι → V) :
    H.h (∑ i, a i • v i) (∑ j, b j • v j) = ∑ i, ∑ j, a i * M.L.cj (b j) * H.h (v i) (v j) := by
  rw [h_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [H.h_smul_left, h_smul_right']; ring
