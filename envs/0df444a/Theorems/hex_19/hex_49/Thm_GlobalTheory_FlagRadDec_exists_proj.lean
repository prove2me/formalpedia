-- Prove2me | Theorems.hex_19.hex_49.Thm_GlobalTheory_FlagRadDec_exists_proj
-- name    : GlobalTheory.FlagRadDec.exists_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:20:48.315878+00:00
-- url     : https://prove2.me/theorems/1949f30b-e14f-5c71-af9c-66ceb389a0e2
-- title:
--   Flag Rad Dec: exists proj
-- statement:
--   The Flag Rad Dec construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameHypPlanesTorus.lean#L27-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameHypPlanesTorus.lean#L27-L63

import Mathlib
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b2.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerRestrictsToOrthocomp
import Definitions.hex_a3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameHypPlanesTorus
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_9c.hex_fc.Thm_GlobalTheory_ColPeriodCompare_exists_proj
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_IsoTorus_exists_proj
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_68.hex_83.Thm_GlobalTheory_RealIwasawa_exists_proj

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.GLTwo
noncomputable section
open GlobalTheory GlobalTheory.FlagRadDec
open Matrix GlobalTheory.PlaneProj GlobalTheory.IsoPlaneProj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.FlagRadDec.exists_proj (hσ : ∀ x, σ (σ x) = x) {n n₁ : ℕ} {H : Plane E n n₁} {Y : Spc F E n} {Y₁ : Spc F E n₁}
    (hI : IsHypPlane σ H Y Y₁) (hskew : ∀ i j, σ (Y.J j i) = -Y.J i j) (hd : Y₁.J.det ≠ 0) (p : UA σ Y.J)
    (hp : mat p *ᵥ incV F H.x = incV F H.x) : ∃ h₁ : UA σ Y₁.J,
      ∀ z : Fin n₁ → AE F E, ∃ a : AE F E, mat p *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ (mat h₁ *ᵥ z) + a • incV F H.x := by sorry
