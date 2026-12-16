-- Prove2me | solution 1 for GlobalTheory.ShareOn.OneFrame.exists_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:05:47.559893+00:00
-- url     : https://prove2.me/submissions/8458ec27-595a-4a91-a799-60b42b55361a

import Mathlib
import Definitions.hex_3e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspOfMovesAt
import Definitions.hex_63.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryTriangularPeriodsOfFramePointMove
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRationalIsometryOfTraceIsometry
import Definitions.hex_5f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotAntiIsometryOfTriangularRelatedPeriods
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FramesDifferByIsometryAndTriangularOfPeriods
import Definitions.hex_3c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPoints
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_e3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransporterMovesFrameReadsInverse
import Theorems.hex_25.hex_e1.Thm_GlobalTheory_ShareOn_OneFrame_bijMod_of_inv
import Theorems.hex_58.hex_87.Thm_GlobalTheory_ShareOn_OneFrame_exists_scalars
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_09.hex_3f.Thm_P2M_Formalism_FourierDecayAlt_P_S3x8_map_smul__256ab68aac63
import Theorems.hex_24.hex_4d.Thm_P2M_Formalism_GM_leadingTermLemmas_map_smul__bc719bbdb6cf
import Theorems.hex_b5.hex_82.Thm_P2M_PI_TermsAtPtFiniteW_CellW_map_smul__ec4bcfeae163
import Theorems.hex_02.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_mem_latP
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open GlobalTheory GlobalTheory.ShareOn GlobalTheory.ShareOn.OneFrame
open NumberField Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
namespace GlobalTheory.ShareOn.OneFrame
theorem _root_.solution (D : D7) {I : Ideal (𝓞 D.host.E)} (hI : I ≠ ⊥) (r : ℕ) :
    ∃ (s : D.host.E) (f : ∀ Λ : Submodule (𝓞 D.host.E) (Fin r → D.host.E), Λ →ₗ[𝓞 D.host.E] lattice₂ D Λ),
      (∀ Λ, BijMod I (f Λ)) ∧ ∀ Λ z, (f Λ z : Fin r → D.host.E) = s • (z : Fin r → D.host.E) := by
  obtain ⟨s, α, m, hs, hα, hm, h1⟩ := exists_scalars D hI
  let f : ∀ Λ : Submodule (𝓞 D.host.E) (Fin r → D.host.E), Λ →ₗ[𝓞 D.host.E] lattice₂ D Λ := fun Λ =>
    { toFun := fun z => ⟨s • (z : Fin r → D.host.E), mem_latP.2 fun a ha => by
        obtain ⟨c, hc⟩ := hs a ha
        rw [smul_smul, mul_comm, ← hc]
        exact Λ.smul_mem c z.2⟩
      map_add' := fun z w => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c z => Subtype.ext (smul_comm s c (z : Fin r → D.host.E)) }
  let g : ∀ Λ : Submodule (𝓞 D.host.E) (Fin r → D.host.E), lattice₂ D Λ →ₗ[𝓞 D.host.E] Λ := fun Λ =>
    { toFun := fun z => ⟨α • (z : Fin r → D.host.E), mem_latP.1 z.2 α hα⟩
      map_add' := fun z w => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c z => Subtype.ext (smul_comm α c (z : Fin r → D.host.E)) }
  refine ⟨s, f, fun Λ => bijMod_of_inv (f Λ) (g Λ) hm (fun a => Subtype.ext ?_) (fun a => Subtype.ext ?_),
    fun _ _ => rfl⟩
  · change (a : Fin r → D.host.E) = α • s • (a : Fin r → D.host.E) + (m : D.host.E) • (a : Fin r → D.host.E)
    rw [smul_smul, ← add_smul, mul_comm, h1, one_smul]
  · change (a : Fin r → D.host.E) = s • α • (a : Fin r → D.host.E) + (m : D.host.E) • (a : Fin r → D.host.E)
    rw [smul_smul, ← add_smul, h1, one_smul]
end GlobalTheory.ShareOn.OneFrame
