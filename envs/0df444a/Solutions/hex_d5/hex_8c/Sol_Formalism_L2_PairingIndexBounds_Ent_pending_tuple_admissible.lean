-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.pending_tuple_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:37:29.931889+00:00
-- url     : https://prove2.me/submissions/6ddbf36c-5da2-47fe-bcb2-a112c9c80107

import Definitions.hex_2d.hex_cf.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_FinalOf
import Definitions.hex_8a.hex_0d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_XShape
import Definitions.hex_1e.hex_8e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_BranchingSourceIdentity
import Definitions.hex_53.hex_c2.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FrameEdgeIdentityHolds
import Definitions.hex_28.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_TransposedFrameImageBlockwiseHolds
import Definitions.hex_8a.hex_5e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SubDRenameHvE
import Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
import Definitions.hex_9c.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SumIccEqRange
import Definitions.hex_27.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_LatticeShapeMiddleHolds
import Theorems.hex_04.hex_ed.Thm_Formalism_L2_PairingIndexBounds_Ent_branching_source_identity
import Theorems.hex_c2.hex_62.Thm_Formalism_L2_PairingIndexBounds_Ent_branching_target_identity
import Theorems.hex_dc.hex_c5.Thm_Formalism_L2_PairingIndexBounds_Ent_frame_change_injective_holds
import Theorems.hex_fe.hex_f5.Thm_Formalism_L2_PairingIndexBounds_Ent_frame_edge_identity_holds
import Theorems.hex_3f.hex_46.Thm_Formalism_L2_PairingIndexBounds_Ent_frame_shape_identity_holds
import Theorems.hex_17.hex_2d.Thm_Formalism_L2_PairingIndexBounds_Ent_lattice_shape_middle_holds
import Theorems.hex_27.hex_72.Thm_Formalism_L2_PairingIndexBounds_Ent_lattice_shape_unit_holds
import Theorems.hex_5d.hex_42.Thm_Formalism_L2_PairingIndexBounds_Ent_lattice_span_normal_holds
import Theorems.hex_4c.hex_4b.Thm_Formalism_L2_PairingIndexBounds_Ent_pending_tuple_admissible_of_shape
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : CEmbC X.G)
    (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv)
    {g : Formalism.MainNotions.GL3Theta.G1 p} (hLT : LTIso g) {T : Type} (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ T)
    (F : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (T × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) ℂ_[p])
theorem solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.FormalGroupSystem.adm7 D X (pendT X E hfin hst hLT pos F) := by
  exact pending_tuple_admissible_of_shape X E hfin hst hLT pos F frame_shape_identity_holds branching_source_identity branching_target_identity frame_change_injective_holds lattice_span_normal_holds lattice_shape_middle_holds lattice_shape_unit_holds
    frame_edge_identity_holds D
