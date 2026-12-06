-- Prove2me | solution 1 for GlobalTheory.ThK.GLTwo.toGAd_mem_ratPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:16:13.597487+00:00
-- url     : https://prove2.me/submissions/e281c405-fbfe-41d4-abb2-7a307dceb124

import Mathlib
import Definitions.hex_1e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameGLTwoDecomposition
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDet
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_7b.hex_fa.Thm_GlobalTheory_AutFunCompare_inclA_injective
import Theorems.hex_72.hex_85.Thm_GlobalTheory_AutFunCounterexample_cT_map_gen
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.GLTwo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.GLTwo
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {c : E} (hc : c ≠ 0)
    (g : UA σ J) : toGAd hσ J hc g ∈ ratPts σ (c • J.map σ) ↔ g ∈ ratU σ J := by
  constructor
  · intro h
    obtain ⟨v, -, hv2⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 h)
    exact Subgroup.mem_subgroupOf.2 ⟨v, hv2⟩
  · intro h
    obtain ⟨m, hm⟩ := Subgroup.mem_subgroupOf.1 h
    refine Subgroup.mem_subgroupOf.2 (Subgroup.mem_map.2 ⟨m, ?_, hm⟩)
    have h2 := (toGAd hσ J hc g).2
    have e : (toGAd hσ J hc g).1.1 = m.1.map (inclR (F := F) (AF F)) := by
      change g.1.1 = _
      rw [← hm]; rfl
    change Formalism.UG.cT _ (toGAd hσ J hc g).1.1 * Matrix.map _ (inclR (F := F) (AF F)) * (toGAd hσ J hc g).1.1 =
      Matrix.map _ (inclR (F := F) (AF F)) at h2
    rw [e, GlobalTheory.AutFunCounterexample.cT_map_gen, ← Matrix.map_mul, ← Matrix.map_mul] at h2
    exact Matrix.map_injective GlobalTheory.AutFunCompare.inclA_injective h2
end GlobalTheory.ThK.GLTwo
