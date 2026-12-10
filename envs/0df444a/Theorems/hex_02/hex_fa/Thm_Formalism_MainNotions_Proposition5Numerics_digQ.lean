-- Prove2me | Theorems.hex_02.hex_fa.Thm_Formalism_MainNotions_Proposition5Numerics_digQ
-- name    : Formalism.MainNotions.Proposition5Numerics.digQ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:50:35.167482+00:00
-- url     : https://prove2.me/theorems/02fa853f-68f2-5262-90c1-f1f5395d9617
-- title:
--   Proposition5 Numerics: dig Q
-- statement:
--   The Proposition5 Numerics construction uses the dig Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/BinomCombFOnFinset.lean#L22-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/BinomCombFOnFinset.lean#L22-L104

import Definitions.hex_b8.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DigAbs
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_99.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_BinomCombFOnFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.Joints Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.Proposition5Numerics.digQ (D : Formalism.BasicNotions.D7) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (σ : Type) [Fintype σ] (g rho : σ → ℕ)
    (hrho : ∀ v, rho v < p ^ g v) :
    (∀ be : σ → ℕ, (∏ v, gamR (p ^ g v) (rho v) (be v)) ≠ 0 ∧
      padicValRat p (∏ v, gamR (p ^ g v) (rho v) (be v)) = 0) ∧
    ∀ (inv : Bool) (c : ℕ), ∃ (T : Finset (σ → ℕ)) (q : (σ → ℕ) → ℚ),
      (∀ j ∈ T, ∑ k, j k ≤ 4 * c ∧ PadicGe p (q j) 0) ∧
      ∀ be : σ → ℕ, PadicGe p ((if inv then (∏ v, gamR (p ^ g v) (rho v) (be v))⁻¹
          else (∏ v, gamR (p ^ g v) (rho v) (be v))) - ∑ j ∈ T, q j * ∏ k, ((be k).choose (j k) : ℚ)) c := by sorry
