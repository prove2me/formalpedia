-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.matRel_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:36:40.934784+00:00
-- url     : https://prove2.me/submissions/ccd4f88f-0887-40ab-8612-0926098ce13a

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_5f.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellInv
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_6c.hex_a5.Thm_Formalism_MainNotions_BridgeLemma_cell_inv
import Theorems.hex_00.hex_60.Thm_Formalism_MainNotions_BridgeLemma_cinv_det_up
import Theorems.hex_97.hex_9a.Thm_Formalism_MainNotions_BridgeLemma_cinv_inv_up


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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
variable {K : Type} [Field K] [StarRing K] {r : ℕ}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution {n : ℕ} {L M U : Matrix (Fin n) (Fin n) K} (hL : IsLoUni L) (hU : IsUpUni U) (hM : MatRel M) :
    MatRel (L * M * U) := by
  have hLt : IsUpUni Lᵀ := fun i j => ⟨fun h => (hL j i).1 h, fun h => (hL j i).2 h.symm⟩
  have hLinv : IsLoUni L⁻¹ := by
    have h1 := cinv_inv_up hLt
    rw [← Matrix.transpose_nonsing_inv] at h1
    intro i j
    exact ⟨fun h => (h1 j i).1 h, fun h => (h1 j i).2 h.symm⟩
  have hLd : IsUnit L.det := by
    have : L.det = 1 := by rw [← Matrix.det_transpose]; exact cinv_det_up hLt
    rw [this]
    exact isUnit_one
  have hUd : IsUnit U.det := by
    rw [cinv_det_up hU]
    exact isUnit_one
  have key : L⁻¹ * (L * M * U) * U⁻¹ = M := by
    rw [mul_assoc L M U, ← mul_assoc L⁻¹ L, Matrix.nonsing_inv_mul L hLd, one_mul, mul_assoc,
      Matrix.mul_nonsing_inv U hUd, mul_one]
  exact cell_inv K n L⁻¹ (L * M * U) U⁻¹ hLinv (cinv_inv_up hU) (by rw [key]; exact hM)
end Formalism.L2.SG.Pf.FinXP
