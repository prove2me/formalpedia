-- Prove2me | Theorems.hex_39.hex_6f.Thm_GlobalTheory_ThK_GLTwo_IsHypPlane_mem_unip_iff
-- name    : GlobalTheory.ThK.GLTwo.IsHypPlane.mem_unip_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:05.069696+00:00
-- url     : https://prove2.me/theorems/396f32b2-06eb-5a65-a897-645aa7160432
-- title:
--   Is Hyp Plane: mem unip iff
-- statement:
--   The Is Hyp Plane construction uses the mem unip iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousToGAd.lean#L76-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousToGAd.lean#L76-L87

import Mathlib
import Definitions.hex_1e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameGLTwoDecomposition
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDet
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Theorems.hex_70.hex_5d.Thm_GlobalTheory_Cusp_IsoFlag_mem_unip_iff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_58.hex_b3.Thm_GlobalTheory_UnipCocptForm_mem_unip_iff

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

theorem GlobalTheory.ThK.GLTwo.IsHypPlane.mem_unip_iff (hσ : ∀ x, σ (σ x) = x) {n n₁ : ℕ} {H : Plane E n n₁} {W : Spc F E n}
    {W₁ : Spc F E n₁} (h : IsHypPlane σ H W W₁) (hsk : ∀ i j, σ (W.J j i) = -W.J i j) (hd : W₁.J.det ≠ 0) {c : E}
    (hc : c ≠ 0) {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E} (hW : IsWittFrame σ (c • W.J.map σ) X Y) (h0 : 0 < r)
    (hX : ∀ k, X k ⟨0, h0⟩ = H.x k) (g : UA σ W.J) :
    g ∈ unip σ W H ↔ toGAd hσ W.J hc g ∈ GlobalTheory.StdPar.unip σ (c • W.J.map σ) X {⟨0, h0⟩} := by sorry
