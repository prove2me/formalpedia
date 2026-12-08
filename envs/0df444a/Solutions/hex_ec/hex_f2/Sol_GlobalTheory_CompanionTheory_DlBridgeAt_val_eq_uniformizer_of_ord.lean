-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DlBridgeAt.val_eq_uniformizer_of_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:40:50.814666+00:00
-- url     : https://prove2.me/submissions/1d9b7b40-b59b-4941-926a-5e6f65e06d1d

import Mathlib
import Definitions.hex_63.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ExpToSat
import Definitions.hex_c7.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardResidueEqQV
import Definitions.hex_d2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaBlocksExponent
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ee.hex_f2.Thm_GlobalTheory_SmGL_ord_eq_one
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_SmGL_ord_eq_zero_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.CuspRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DlBridgeAt
namespace GlobalTheory.CompanionTheory.DlBridgeAt
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ϖ : kˣ) (h : ord k ϖ = 1) :
    valuation k (ϖ : k) = uniformizer k := by
  obtain ⟨y, hy⟩ := valuation_surjective (uniformizer k)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact uniformizer_ne_zero hy.symm
  have hu : valuation k ((Units.mk0 y hy0 : kˣ) : k) = uniformizer k := hy
  have h1 : ord k (Units.mk0 y hy0) = 1 := ord_eq_one hu
  have h2 : ord k (ϖ * (Units.mk0 y hy0)⁻¹) = 0 := by
    have h3 := ord_mul k (ϖ * (Units.mk0 y hy0)⁻¹) (Units.mk0 y hy0)
    rw [inv_mul_cancel_right] at h3
    omega
  have h4 := ord_eq_zero_iff.1 h2
  rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hu] at h4
  have hne : uniformizer k ≠ 0 := uniformizer_ne_zero
  exact (mul_inv_eq_one₀ hne).1 h4
end GlobalTheory.CompanionTheory.DlBridgeAt
