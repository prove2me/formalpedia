-- Prove2me | Theorems.hex_14.hex_3c.Thm_GlobalTheory_ThetaDecay_dH_realAd_smul
-- name    : GlobalTheory.ThetaDecay.dH_realAd_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T23:07:30.266489+00:00
-- url     : https://prove2.me/theorems/143ce273-891f-5d7b-aeea-3c98663e62a9
-- title:
--   Theta Decay: d H real Ad smul
-- statement:
--   The Theta Decay construction uses the d H real Ad smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DHRealAdSmul.lean#L51-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DHRealAdSmul.lean#L51-L61

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.ThetaDecay
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThetaDecay.dH_realAd_smul (ψ : AddChar (AF F) ℂ) (c : ℝ) (w : (κ → AF F) × (κ → AF F)) (Φ : (κ → AF F) → ℂ) :
    dH ψ (realAd F c • w) Φ = (c : ℂ) • dH ψ w Φ := by sorry
