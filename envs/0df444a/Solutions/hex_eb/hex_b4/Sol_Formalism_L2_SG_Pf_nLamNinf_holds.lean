-- Prove2me | solution 1 for Formalism.L2.SG.Pf.nLamNinf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:04:39.886275+00:00
-- url     : https://prove2.me/submissions/e3aa52f3-aeb7-44bb-91a8-212cce0682c8

import Mathlib
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Theorems.hex_05.hex_e4.Thm_Formalism_L2_SG_Pf_Vanish2_tr_flag
import Theorems.hex_31.hex_a5.Thm_Formalism_L2_SG_Pf_Vanish2_tr_orth
import Theorems.hex_f9.hex_1e.Thm_Formalism_L2_SG_Pf_Vanish2_hfL_apply
import Theorems.hex_3b.hex_2e.Thm_Formalism_L2_SG_Pf_Vanish2_hJL_apply
import Theorems.hex_aa.hex_10.Thm_Formalism_L2_SG_Pf_Vanish2_rvHom_apply
import Theorems.hex_38.hex_c3.Thm_P2M_Formalism_L2_SG_Pf_Vanish2_rv_smul__86be5520494e
import Theorems.hex_06.hex_93.Thm_P2M_Formalism_L2_SG_Pf_Vanish2_rv_span__b62b33f9c42a
import Theorems.hex_75.hex_63.Thm_Formalism_L2_SG_Pf_Vanish2_hef_crd
import Theorems.hex_81.hex_b0.Thm_Formalism_L2_SG_Pf_Vanish2_nlam_e
import Theorems.hex_8e.hex_10.Thm_Formalism_L2_SG_Pf_Vanish2_nilradical_lattice_z_mem_span
import Theorems.hex_80.hex_50.Thm_Formalism_L2_SG_Pf_Vanish2_nlam_orth
import Theorems.hex_14.hex_61.Thm_Formalism_L2_SG_Pf_Level_rvHom_apply
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Vanish2
namespace Formalism.L2.SG.Pf
theorem _root_.solution : Formalism.L2.SG.TermOp.Vanish.NLamNinf := by
  intro D X u Λ x n hx hn v
  obtain ⟨M, -, h1, -, h3⟩ := hx
  have hG : ∀ y, uMat (x.1 v) *ᵥ rvHom X.B.I v y = rvHom X.B.I v ((M : Matrix _ _ _) *ᵥ y) := by
    intro y
    rw [rvHom_apply, rvHom_apply, h1 v]
    exact rv_mulVec X v _ y
  refine ⟨⟨fun a => ?_, ?_⟩, fun y hy => ?_⟩
  · exact tr_flag (X.B.I.φ v) (rvHom X.B.I v) (rv_smul' X.B.I v) _ _ hG X.eR _ _ (nlam_e X hn h3 a)
  · have := tr_flag (X.B.I.φ v) (rvHom X.B.I v) (rv_smul' X.B.I v) _ _ hG X.eR Set.univ _
      (by rw [Set.image_univ]; exact nilradical_lattice_z_mem_span X hn h3)
    unfold spanLt
    rw [← range_eq_image_lt]
    rwa [Set.image_univ] at this
  · have := tr_orth (X.B.I.φ v) (rvHom X.B.I v) (rv_smul' X.B.I v) (rv_span' X.B.I v)
      (fun x => hfL (starRingEnd X.B.I.E) X.B.I.J x) (fun x => hJL (X.B.I.ε v) x)
      (fun x y => by rw [hJL_apply, hfL_apply, rvHom_apply, rvHom_apply]; exact hJ_rv X v x y)
      X.eR X.fR (hef_crd X) _ _ hG (nlam_orth X hn h3) y hy
    unfold spanLt
    rw [← range_eq_image_lt]
    exact this
end Formalism.L2.SG.Pf
