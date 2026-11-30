-- Prove2me | Theorems.hex_0b.hex_bb.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cf_ge_two
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.cf_ge_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:56:08.357953+00:00
-- url     : https://prove2.me/theorems/0bbbce3d-d104-5e97-b6e8-8ff3febd9662
-- title:
--   Frame Bound From Bessel Torus: cf ge two
-- statement:
--   The Frame Bound From Bessel Torus construction uses the cf ge two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrameFactorGe.lean#L56-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrameFactorGe.lean#L56-L74

import Definitions.hex_5a.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BcWeightEqZeroOf
import Definitions.hex_97.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameFactorGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.cf_ge_two (hτ : 1 < τ) (Cf : ℝ) (A A₁ : (Fin r → ℂ) × ℂ → ENNReal) (K : ℝ) (hK : 0 < K)
    (h1 : ∀ p, A₁ (sBig r 1 τ p) ≤
      ENNReal.ofReal (K * (max τ τ⁻¹ ^ (Cf * ((2 * r + 2 : ℕ) : ℝ)))) * A p)
    (h2 : ∀ p, ENNReal.ofReal K * A p ≤
      ENNReal.ofReal (max τ τ⁻¹ ^ (Cf * ((2 * r + 2 : ℕ) : ℝ))) * A₁ (sBig r 1 τ p))
    (hint : ∫⁻ p, A₁ p = ENNReal.ofReal K * ∫⁻ p, A p) (h0 : ∫⁻ p, A p ≠ 0) (htop : ∫⁻ p, A p ≠ ⊤) :
    2 ≤ Cf := by sorry
