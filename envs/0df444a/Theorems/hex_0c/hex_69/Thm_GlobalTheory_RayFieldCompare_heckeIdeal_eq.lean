-- Prove2me | Theorems.hex_0c.hex_69.Thm_GlobalTheory_RayFieldCompare_heckeIdeal_eq
-- name    : GlobalTheory.RayFieldCompare.heckeIdeal_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:53:34.236245+00:00
-- url     : https://prove2.me/theorems/0c69d410-738c-4680-a327-02869b095665
-- title:
--   Ray Field Compare: hecke Ideal eq
-- statement:
--   The Ray Field Compare construction uses the hecke Ideal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ForallHeckeIdealIff.lean#L188-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ForallHeckeIdealIff.lean#L188-L206

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RayFieldCompare
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors Pointwise
variable {K : Type} [Field K] [NumberField K]
variable (L : Type) [Field L] [NumberField L] [Algebra K L]

theorem GlobalTheory.RayFieldCompare.heckeIdeal_eq [IsAbelianGalois K L] (𝔪 : Ideal (𝓞 K)) (ψ : idealsPrimeTo 𝔪 →* (L ≃ₐ[K] L))
    (hψ : ∀ 𝔭 h, UnramIn L 𝔭 ∧ IsFrob L 𝔭 (ψ (primeElt 𝔪 𝔭 h))) (χ : (L ≃ₐ[K] L) →* ℂˣ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (J : idealsPrimeTo 𝔪) (hJ : (J.1 : FractionalIdeal (𝓞 K)⁰ K) = I) :
    heckeIdeal L χ I = χ (ψ J) := by sorry
