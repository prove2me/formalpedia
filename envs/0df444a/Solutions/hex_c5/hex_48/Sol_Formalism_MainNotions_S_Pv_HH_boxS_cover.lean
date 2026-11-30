-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.HH.boxS_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:28:11.752437+00:00
-- url     : https://prove2.me/submissions/e1dab6b5-9da0-4bb4-ba50-657b2c3a6386

import Definitions.hex_63.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHInt
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Definitions.hex_4c.hex_e0.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_CoveringOfTransferenceVariant
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_c1.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHRed
import Theorems.hex_3c.hex_12.Thm_Formalism_MainNotions_S_Pv_HH_norm_embS_eq
import Theorems.hex_b8.hex_34.Thm_Formalism_HermitianLatticeCounting_P_covering_of_transference
import Theorems.hex_f0.hex_c8.Thm_Formalism_MainNotions_S_Pv_HH_coe_mem_intS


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
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.S.Pv.HH
theorem _root_.solution : ∀ x : D.host.E, ∃ a ∈ intS D, x + a ∈ boxS D := by
  intro x
  have hc : ∀ w : InfinitePlace D.host.E, w.IsComplex := by
    haveI := Formalism.MainNotions.BesselShellMomentBounds.instCM D
    exact fun w => NumberField.IsTotallyComplex.isComplex w
  obtain ⟨a, ha⟩ := Formalism.HermitianLatticeCounting.P.covering_of_transference D.host.E hc (fun w => - w.embedding x)
  refine ⟨(a : D.host.E), coe_mem_intS D a, fun τ => ?_⟩
  rw [norm_embS_eq, ← InfinitePlace.norm_embedding_eq]
  have := ha (Formalism.MainNotions.BesselShellMomentBounds.plOf D τ)
  rw [map_add, show (Formalism.MainNotions.BesselShellMomentBounds.plOf D τ).embedding x + (Formalism.MainNotions.BesselShellMomentBounds.plOf D τ).embedding (a : D.host.E) =
    -(-(Formalism.MainNotions.BesselShellMomentBounds.plOf D τ).embedding x - (Formalism.MainNotions.BesselShellMomentBounds.plOf D τ).embedding (a : D.host.E)) by ring, norm_neg]
  exact this
end Formalism.MainNotions.S.Pv.HH
