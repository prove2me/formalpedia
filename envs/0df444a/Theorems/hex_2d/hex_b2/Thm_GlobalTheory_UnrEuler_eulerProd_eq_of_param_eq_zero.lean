-- Prove2me | Theorems.hex_2d.hex_b2.Thm_GlobalTheory_UnrEuler_eulerProd_eq_of_param_eq_zero
-- name    : GlobalTheory.UnrEuler.eulerProd_eq_of_param_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:12.338098+00:00
-- url     : https://prove2.me/theorems/2db2d989-05a0-507a-8987-c333d0bf4f8d
-- title:
--   Unr Euler: euler Prod eq of param eq zero
-- statement:
--   The Unr Euler construction uses the euler Prod eq of param eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateTorsionPointCompat.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateTorsionPointCompat.lean#L9-L20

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

theorem GlobalTheory.UnrEuler.eulerProd_eq_of_param_eq_zero {K : Type} [Field K] [NumberField K]
    {T T' : Set (HeightOneSpectrum (𝓞 K))} {c : Fam K} (hT : T' ⊆ T) (h : ∀ w ∈ T, w ∉ T' → c w = 0) (s : ℂ) :
    eulerProd T' c s = eulerProd T c s := by sorry
