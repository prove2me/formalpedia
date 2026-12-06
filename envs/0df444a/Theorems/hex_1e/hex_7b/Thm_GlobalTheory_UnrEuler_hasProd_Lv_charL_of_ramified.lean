-- Prove2me | Theorems.hex_1e.hex_7b.Thm_GlobalTheory_UnrEuler_hasProd_Lv_charL_of_ramified
-- name    : GlobalTheory.UnrEuler.hasProd_Lv_charL_of_ramified
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:25:35.383097+00:00
-- url     : https://prove2.me/theorems/1e7b4924-d648-52b2-b279-7be675d832af
-- title:
--   Unr Euler: has Prod Lv char L of ramified
-- statement:
--   The Unr Euler construction uses the has Prod Lv char L of ramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateTorsionPointCompat.lean#L22-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateTorsionPointCompat.lean#L22-L39

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTorsionPointCompat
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
open GlobalTheory GlobalTheory.UnrEuler

theorem GlobalTheory.UnrEuler.hasProd_Lv_charL_of_ramified {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ν : Chr F E) (T S₀ : Set (Pl F)) (hT : S₀ ⊆ T)
    (h : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ T → w.under (𝓞 F) ∉ S₀ → ¬ UnrAt ν w) (s : ℂ)
    (hs : 1 < s.re) : Converges (above E T) (charFam ν) s ∧
      HasProd (fun v : {v : Pl F // v ∉ T} => Lv (charFam ν) v.1 s) (charL ν S₀ s) := by sorry
