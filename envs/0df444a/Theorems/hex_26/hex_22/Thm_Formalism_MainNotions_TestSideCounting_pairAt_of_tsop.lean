-- Prove2me | Theorems.hex_26.hex_22.Thm_Formalism_MainNotions_TestSideCounting_pairAt_of_tsop
-- name    : Formalism.MainNotions.TestSideCounting.pairAt_of_tsop
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:49:07.165768+00:00
-- url     : https://prove2.me/theorems/2622c22d-d68e-5181-ac6f-a737a8d58d11
-- title:
--   Test Side Counting: pair At of tsop
-- statement:
--   The Test Side Counting construction uses the pair At of tsop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestCloudBOfThree.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestCloudBOfThree.lean#L59-L67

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

theorem Formalism.MainNotions.TestSideCounting.pairAt_of_tsop (c0 : ℕ) (bK : ℝ) (e : Edge W Qq (m + 1)) (he : IsEdge p n' r e)
    (Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf (flW (m := m) d)))
    (hsize : ((kap1 p lam + kap1 p (flW (m := m) d) : ℕ) : ℝ) ≤ bK)
    (hon : OntoAt p n' ι σ w r d rest lam e.dual)
    (h : TSOpAt p n' (W := W) ι σ w r TT d rest lam c0 Θ) : PairAt p n' ι σ w r TT d rest lam c0 bK e Θ := by sorry
