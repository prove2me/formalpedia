-- Prove2me | Theorems.hex_12.hex_f2.Thm_GlobalTheory_ThK_ZFinHasDer_hasDerivAt_I_derR
-- name    : GlobalTheory.ThK.ZFinHasDer.hasDerivAt_I_derR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:50:11.208481+00:00
-- url     : https://prove2.me/theorems/12f2e2d8-d4ca-5919-adaf-c68817f0552a
-- title:
--   ZFin Has Der: has Deriv At I der R
-- statement:
--   The ZFin Has Der construction uses the has Deriv At I der R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralRealLineSmooth.lean#L57-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralRealLineSmooth.lean#L57-L72

import Mathlib
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralSmoothAlongRealLines
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRealLineSmooth
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ZFinHasDer
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem GlobalTheory.ThK.ZFinHasDer.hasDerivAt_I_derR : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ (c : E) (hc : c ≠ 0), σ c = -c → ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M,
    ∀ γ : ℝ → GAd σ (c • G.W.J.map σ), IsRealLine σ (c • G.W.J.map σ) γ →
      ∀ h, HasDerivAt (fun t : ℝ => G.M.I om (om (1, back hσ G.W.J hc γ t) Φ) h) (G.M.I om (derR om (back hσ G.W.J hc γ) Φ) h) 0 := by sorry
