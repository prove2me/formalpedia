-- Prove2me | solution 1 for GlobalTheory.DetEqv.Pairing.stab_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:29:40.064439+00:00
-- url     : https://prove2.me/submissions/c6ce88da-c0f7-45c1-adc2-a9f54a39bda7

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_8c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeInvLeviEmb
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_1c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGlLocalComponentExponentLeOne
import Definitions.hex_09.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfApplyOne
import Theorems.hex_9a.hex_ac.Thm_GlobalTheory_DetEqv_Pairing_continuous_invT
import Theorems.hex_a6.hex_f5.Thm_GlobalTheory_DetEqv_Pairing_om_invT
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_fa.hex_ab.Thm_GlobalTheory_SplitWeil_om_isSmoothRepresentation
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.PRep
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.Pairing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.DetEqv.Pairing
theorem _root_.solution (α : kˣ →* ℂˣ) (hα : IsSmoothChar α) {n d : ℕ} (Φ : SB (Matrix (Fin n) (Fin d) k)) :
    {h : GL (Fin d) k | ∀ X, (Φ : Matrix (Fin n) (Fin d) k → ℂ) X =
      ((α (Matrix.GeneralLinearGroup.det h))⁻¹ : ℂˣ) *
        ((nabs k (Matrix.GeneralLinearGroup.det h) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (Φ : Matrix (Fin n) (Fin d) k → ℂ) (X * Matrix.transpose ((h⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k))} ∈
      nhds (1 : GL (Fin d) k) := by
  have hO := (om_isSmoothRepresentation k (Fin d) (Fin n) α hα).2.2.2.2 Φ.1 Φ.2
  have hc : Continuous (fun h : GL (Fin d) k => (GlobalTheory.SplitFlip.invT h, (1 : GL (Fin n) k))) :=
    continuous_invT.prodMk continuous_const
  refine Filter.mem_of_superset ((hO.preimage hc).mem_nhds ?_) ?_
  · show om α (GlobalTheory.SplitFlip.invT 1) 1 Φ.1 = Φ.1
    rw [map_one]
    exact (om_isSmoothRepresentation k (Fin d) (Fin n) α hα).1 _
  · intro h hh X
    have := congrFun (show om α (GlobalTheory.SplitFlip.invT h) 1 Φ.1 = Φ.1 from hh) X
    rw [om_invT] at this
    exact this.symm
end GlobalTheory.DetEqv.Pairing
