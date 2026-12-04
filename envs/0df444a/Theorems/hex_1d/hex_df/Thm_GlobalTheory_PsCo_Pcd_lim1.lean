-- Prove2me | Theorems.hex_1d.hex_df.Thm_GlobalTheory_PsCo_Pcd_lim1
-- name    : GlobalTheory.PsCo.Pcd.lim1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:40:51.825478+00:00
-- url     : https://prove2.me/theorems/1ddf146e-e4f1-5ebf-aded-be1a664c4a31
-- title:
--   Pcd: lim1
-- statement:
--   The Pcd construction uses the lim1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousFamF.lean#L117-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousFamF.lean#L117-L200

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_21.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PBConjTranspose
import Definitions.hex_f0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StR
import Definitions.hex_65.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousDen
import Definitions.hex_67.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjDiagReNonneg
import Definitions.hex_53.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StExpDeriv
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
import Definitions.hex_9c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivScale
import Definitions.hex_f9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StConstHolds
import Mathlib
import Definitions.hex_5d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFamF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc3
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pcd
variable {n : ℕ}

theorem GlobalTheory.PsCo.Pcd.lim1 (hEB : StEB) (hR : StR) (hL : StExpLow) (hD : StExpDeriv) (hF : StFamBlow)
    (ε : Fin n → Bool) (μ : Measure (UJ ε)) (J : (Mode ε → ℂ) → ℝ) (hJc : Continuous J)
    (hpol : ∀ f : UJ ε → ℂ, Continuous f → HasCompactSupport f →
      ∫ g, f g ∂μ = ∫ B, (J B : ℂ) * ∫ k : KG ε, f (k * eB ε B) ∂(muK ε))
    (G : ℝ → ℝ) (hG : IsProfile (nMode ε) G) (p : ℕ → Poly n) (w : UJ ε → ℂ) (hw : Continuous w) :
    Tendsto (fun t : ℝ => ∫ g, famF ε G p t (toM g) * w g ∂μ) atTop
      (𝓝 ((J 0 : ℂ) * ((∫ v : Mode ε → ℂ, iteratedDeriv (nMode ε) G (∑ x, ‖v x‖ ^ 2) : ℝ) : ℂ) *
        ∫ k, ev (toMK k) (p (nMode ε)) * w k ∂(muK ε))) := by sorry
