-- Prove2me | solution 1 for GlobalTheory.LieIndex.fg_detSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:38:33.162656+00:00
-- url     : https://prove2.me/submissions/87a373d7-b77d-4ca6-88ee-ee7dc82c0451

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
import Theorems.hex_2a.hex_d9.Thm_GlobalTheory_LieIndex_multilinear_mem_span
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.FlatCM
open GlobalTheory GlobalTheory.LieIndex
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.LieIndex
theorem _root_.solution (m : ℕ) {L : Submodule (𝓞 K) V} (h : L.FG) : (detSpan K m L).FG := by
  obtain ⟨S, rfl⟩ := h
  have hfin : {z | ∃ y : Fin m → V, (∀ k, y k ∈ (S : Set V)) ∧ z = exteriorPower.ιMulti K m y}.Finite :=
    ((Set.Finite.pi' fun _ : Fin m => S.finite_toSet).image (exteriorPower.ιMulti K m)).subset
      fun _ ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩
  refine Submodule.fg_def.2 ⟨_, hfin, le_antisymm (Submodule.span_mono fun _ ⟨y, hy, e⟩ =>
    ⟨y, fun k => Submodule.subset_span (hy k), e⟩) (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨y, hy, rfl⟩
  exact multilinear_mem_span ((exteriorPower.ιMulti K m).toMultilinearMap.restrictScalars (𝓞 K)) hy
end GlobalTheory.LieIndex
