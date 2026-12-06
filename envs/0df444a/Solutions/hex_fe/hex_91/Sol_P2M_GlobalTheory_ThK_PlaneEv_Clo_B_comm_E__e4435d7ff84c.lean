-- Prove2me | solution 1 for P2M_GlobalTheory_ThK_PlaneEv_Clo_B_comm_E__e4435d7ff84c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:21:19.36617+00:00
-- url     : https://prove2.me/submissions/5793a416-e14f-459b-98b7-6ffcbf6224b8

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneEvaluationClosureDerivatives
import Theorems.hex_cf.hex_5b.Thm_GlobalTheory_ThK_PlaneEv_Clo_B_comm_E
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.Clo
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {n d d₁ : ℕ} (hd : d = d₁ + 2)
variable (hD : HasDH F (Fin n × Fin d))
namespace GlobalTheory.ThK.PlaneEv.Clo
theorem _root_.solution : ∀ T ∈ Balg hd hD, ∀ S ∈ Ealg hd hD, T * S = S * T := by
  intro T hT
  have : Balg hd hD ≤ Subalgebra.centralizer ℂ (Ealg hd hD : Set _) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨β, hβ, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro S hS
    exact (B_comm_E hd hD β hβ S hS).symm
  intro S hS
  exact ((Subalgebra.mem_centralizer_iff ℂ).1 (this hT) S hS).symm
end GlobalTheory.ThK.PlaneEv.Clo
