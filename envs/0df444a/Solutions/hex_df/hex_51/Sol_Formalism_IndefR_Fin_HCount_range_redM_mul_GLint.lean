-- Prove2me | solution 1 for Formalism.IndefR.Fin.HCount.range_redM_mul_GLint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:05:50.018063+00:00
-- url     : https://prove2.me/submissions/48ed3f88-4164-4230-a24f-8e9c13ccd810

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
import Theorems.hex_f0.hex_55.Thm_Formalism_IndefR_Fin_HCount_intM_of_GLint
import Theorems.hex_a5.hex_4b.Thm_Formalism_IndefR_Fin_HCount_intM_inv_of_GLint
import Theorems.hex_f1.hex_1a.Thm_Formalism_IndefR_Fin_HCount_redM_mul
import Theorems.hex_66.hex_6f.Thm_Formalism_IndefR_Fin_HCount_redM_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.HCount
variable {L : Type} [Field L] (O : Subring L)
variable [IsDiscreteValuationRing O]
namespace Formalism.IndefR.Fin.HCount
theorem _root_.solution {n m : Type} [Fintype n] [DecidableEq n] {M : Matrix m n L} (hM : IntM O M) {k : GL n L}
    (hk : k ∈ Formalism.UG.GLint n O) :
    LinearMap.range (redM O (M * (k : Matrix n n L))).mulVecLin = LinearMap.range (redM O M).mulVecLin := by
  rw [redM_mul O hM (intM_of_GLint O hk), Matrix.mulVecLin_mul]
  apply LinearMap.range_comp_of_range_eq_top
  rw [LinearMap.range_eq_top]
  intro x
  refine ⟨redM O ((k⁻¹ : GL n L) : Matrix n n L) *ᵥ x, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← redM_mul O (intM_of_GLint O hk) (intM_inv_of_GLint O hk),
    Units.mul_inv, redM_one, Matrix.one_mulVec]
end Formalism.IndefR.Fin.HCount
