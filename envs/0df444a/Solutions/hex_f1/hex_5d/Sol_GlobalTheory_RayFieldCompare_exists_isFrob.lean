-- Prove2me | solution 1 for GlobalTheory.RayFieldCompare.exists_isFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:51:49.267471+00:00
-- url     : https://prove2.me/submissions/1a237af8-fe93-4121-a7ef-00cf964a60e7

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
namespace GlobalTheory.RayFieldCompare
theorem _root_.solution [IsGalois K L] (𝔭 : HeightOneSpectrum (𝓞 K)) : ∃ σ, IsFrob L 𝔭 σ := by
  haveI := 𝔭.isPrime
  obtain ⟨⟨P, hP, hl⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) 𝔭.asIdeal
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot P
  haveI : Finite (𝓞 L ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (L ≃ₐ[K] L) P
  refine ⟨σ, P, hP, hl, fun x => ?_⟩
  have := hσ x
  rwa [← hl.over, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply] at this
end GlobalTheory.RayFieldCompare
