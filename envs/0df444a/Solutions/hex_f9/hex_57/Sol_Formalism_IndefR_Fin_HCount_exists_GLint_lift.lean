-- Prove2me | solution 1 for Formalism.IndefR.Fin.HCount.exists_GLint_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:06:19.696191+00:00
-- url     : https://prove2.me/submissions/921e9fc9-1ab5-40ed-a947-6be99b0e83f0

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
import Theorems.hex_41.hex_8c.Thm_Formalism_IndefR_Fin_HCount_redM_map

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
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n (IsLocalRing.ResidueField O))
    (hP : P.det ≠ 0) : ∃ g : GL n L, g ∈ Formalism.UG.GLint n O ∧ redM O (g : Matrix n n L) = P := by
  let Q : Matrix n n O := fun i j => Function.surjInv IsLocalRing.residue_surjective (P i j)
  have hQ : Q.map (IsLocalRing.residue O) = P := by
    ext i j; exact Function.surjInv_eq _ _
  have hdet : IsUnit Q.det := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, RingHom.map_det]
    have : (IsLocalRing.residue O).mapMatrix Q = P := hQ
    rw [this]; exact hP
  have hU : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).2 hdet
  refine ⟨Formalism.UG.bc O.subtype hU.unit, ⟨hU.unit, rfl⟩, ?_⟩
  change redM O (Q.map O.subtype) = P
  rw [redM_map, hQ]
end Formalism.IndefR.Fin.HCount
