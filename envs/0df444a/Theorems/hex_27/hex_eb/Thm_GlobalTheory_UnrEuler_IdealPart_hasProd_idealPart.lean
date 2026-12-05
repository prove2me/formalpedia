-- Prove2me | Theorems.hex_27.hex_eb.Thm_GlobalTheory_UnrEuler_IdealPart_hasProd_idealPart
-- name    : GlobalTheory.UnrEuler.IdealPart.hasProd_idealPart
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:37.485864+00:00
-- url     : https://prove2.me/theorems/27eb9ba3-fad2-5e61-9d55-a17c8fa231c1
-- title:
--   Ideal Part: has Prod ideal Part
-- statement:
--   The Ideal Part construction uses the has Prod ideal Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateGroupPointsInjectiveMul.lean#L45-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateGroupPointsInjectiveMul.lean#L45-L69

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_9c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateGroupPointsInjectiveMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.UnrEuler GlobalTheory.UnrEuler.IdealPart

theorem GlobalTheory.UnrEuler.IdealPart.hasProd_idealPart : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ν : Chr F E) (T : Set (Pl F)) (𝔞 : FractionalIdeal (𝓞 E)⁰ E), 𝔞 ≠ 0 → (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ T → FractionalIdeal.count E w 𝔞 = 0) → ∀ s : ℂ, HasProd (fun v : {v : Pl F // v ∉ T} => ∏ w ∈ aboveF (L := E) F v.1, ((val ν w ^ FractionalIdeal.count E w 𝔞 : ℂˣ) : ℂ) * npow w (-(s * (FractionalIdeal.count E w 𝔞 : ℂ)))) (((idealVal ν 𝔞 : ℂˣ) : ℂ) * (nrm 𝔞 : ℂ) ^ (-s)) := by sorry
