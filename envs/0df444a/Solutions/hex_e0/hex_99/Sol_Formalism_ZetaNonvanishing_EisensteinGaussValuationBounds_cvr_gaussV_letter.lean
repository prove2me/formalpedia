-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds.cvr_gaussV_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:53:20.032529+00:00
-- url     : https://prove2.me/submissions/1b44ad1e-641f-4af0-997d-01681b23870f

import Definitions.hex_89.hex_a5.Def_Formalism_EisensteinCokernelLengths_RationalTailBound
import Definitions.hex_74.hex_3f.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_GaussRam
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f8.hex_df.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LemmaCRam
import Theorems.hex_75.hex_b1.Thm_Formalism_NOK_gaussValMul
import Theorems.hex_74.hex_68.Thm_Formalism_NOK_gaussValUnit
import Theorems.hex_3b.hex_26.Thm_Formalism_ZetaNonvanishing_EisensteinGaussValuationBounds_gaussValEisenstein


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds
open scoped ENNReal
open Formalism.NOK
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ} (he : 1 ≤ e) {x : ℝ} (hx : 0 < x)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (E : Polynomial O) (u : PowerSeries O) (s : ℕ)
    (hEis : EisE ϖ e E (ℓ ^ s)) (hu : IsUnit u) :
    gaussV x (u * (E : PowerSeries O)) = ENNReal.ofReal (min (e : ℝ) (x * (ℓ : ℝ) ^ s)) := by
  have hN : 1 ≤ ℓ ^ s := Nat.one_le_pow _ _ hℓ
  rw [gaussValMul O x hx, gaussValUnit O x hx.le u hu, zero_add,
    gaussValEisenstein O ϖ hϖ e he x hx.le E (ℓ ^ s) hN hEis, Nat.cast_pow]
end Formalism.ZetaNonvanishing.EisensteinGaussValuationBounds
