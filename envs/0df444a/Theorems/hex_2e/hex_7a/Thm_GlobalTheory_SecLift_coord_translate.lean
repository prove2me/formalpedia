-- Prove2me | Theorems.hex_2e.hex_7a.Thm_GlobalTheory_SecLift_coord_translate
-- name    : GlobalTheory.SecLift.coord_translate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:50:07.165459+00:00
-- url     : https://prove2.me/theorems/2e7a685d-d9e5-5b78-8795-648e3d6810e7
-- title:
--   Sec Lift: coord translate
-- statement:
--   The Sec Lift construction uses the coord translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointIntertwines.lean#L143-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointIntertwines.lean#L143-L155

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointIntertwines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SecLift
open Formalism.IndefR.Lev

theorem GlobalTheory.SecLift.coord_translate {D : D7} {V : HSp D} (c : CoefA V) (hc : c.Is) {κ : GA D V} (hκ : κ ∈ GfC V) (a : ℂ)
    {f f' : Bridge.Gf V → c.W} (hf : ∀ h, f' h = a • f (h * (finHom V).rangeRestrict κ)) (ℓ : c.W →ₗ[ℂ] ℂ) (h : GA D V) :
    ℓ (c.ext f' h) = a * ℓ (c.ext f (h * κ)) := by sorry
