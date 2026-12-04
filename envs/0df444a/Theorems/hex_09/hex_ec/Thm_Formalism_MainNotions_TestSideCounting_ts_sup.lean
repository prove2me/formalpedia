-- Prove2me | Theorems.hex_09.hex_ec.Thm_Formalism_MainNotions_TestSideCounting_ts_sup
-- name    : Formalism.MainNotions.TestSideCounting.ts_sup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:49:06.097168+00:00
-- url     : https://prove2.me/theorems/09ec691c-fe74-57ca-af53-44b60939625e
-- title:
--   Test Side Counting: ts sup
-- statement:
--   The Test Side Counting construction uses the ts sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestCloudBOfThree.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestCloudBOfThree.lean#L49-L57

import Definitions.hex_7f.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RhoTopStepOfPair
import Definitions.hex_e8.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
variable (p n' : ℕ) {W Qq O Kf : Type} [CommRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [Field Kf]
  [Algebra O Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (w : O) {m : ℕ} (r : ℕ)
variable (TT : Finset (Fin n')) (d : Fin n' → ℕ) (rest lam : Fin n' → Fin (m + 1) → ℤ)
variable {p n' ι σ w r}

theorem Formalism.MainNotions.TestSideCounting.ts_sup {X : Fin n' → Fin (m + 1) → ℤ} {Ψ : Module.Dual Kf (Vsp Kf X) ≃ₗ[Kf] Vsp Kf X}
    {A : Submodule O (Module.Dual Kf (Vsp Kf X))} {B : Submodule O (Vsp Kf X)} {κ : ℕ}
    (h : scale ((p : Kf) ^ (κ : ℤ)) B ≤ A.map (Ψ.toLinearMap.restrictScalars O)) :
    ∀ y ∈ B, Ψ.symm ((p : Kf) ^ κ • y) ∈ A := by sorry
