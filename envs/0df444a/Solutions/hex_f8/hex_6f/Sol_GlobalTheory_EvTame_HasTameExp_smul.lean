-- Prove2me | solution 1 for GlobalTheory.EvTame.HasTameExp.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:56:56.979304+00:00
-- url     : https://prove2.me/submissions/f08e2383-0833-4401-8449-a657ff089723

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
import Definitions.hex_42.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedProductMemSchwartz
import Definitions.hex_12.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationGoodModelsIntertwine
import Theorems.hex_17.hex_5d.Thm_GlobalTheory_EvTame_pureA_smul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DoublingEv
noncomputable section
open GlobalTheory GlobalTheory.EvTame
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.EvTame
namespace HasTameExp
theorem _root_.solution {κ κ' : Type} [Fintype κ] [Fintype κ'] {T : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ' → AF F) → ℂ)}
    {g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ} (c : ℂ) (h : HasTameExp T g) : HasTameExp T (c • g) := by
  obtain ⟨ι, _, P, k, hk, e⟩ := h
  refine ⟨ι, inferInstance, P, fun j => c • k j, fun j => Submodule.smul_mem _ c (hk j), fun f => ?_⟩
  rw [pureA_smul, map_smul, e, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => (pureA_smul _ c _).symm
end HasTameExp
end GlobalTheory.EvTame
