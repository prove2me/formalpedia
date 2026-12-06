-- Prove2me | Theorems.hex_3a.hex_23.Thm_UpperTheory_V_Ws_H5_TwMap_trans
-- name    : UpperTheory.V.Ws.H5.TwMap.trans
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:55:41.409604+00:00
-- url     : https://prove2.me/theorems/3a23e525-447d-52dd-a154-15caa82ea5eb
-- title:
--   Tw Map: trans
-- statement:
--   The Tw Map construction uses the trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/IsTwistTwD.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/IsTwistTwD.lean#L102-L104

import Definitions.hex_eb.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ArithmeticPointClassicality
import Definitions.hex_e5.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_IsTwistTwD
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.H5
variable {l : ℕ} [Fact l.Prime]
variable {F : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {n : ℕ} {r : Resid F O n}

theorem UpperTheory.V.Ws.H5.TwMap.trans {B : UniversalOrdinaryDeterminantRing r} {R : Type} [CommRing R] {f₀ f₁ f₂ : B.B →+* R} {γ γ' : F.G₀ →* Rˣ}
    (h : TwMap B f₀ f₁ γ) (h' : TwMap B f₁ f₂ γ') : TwMap B f₀ f₂ (γ * γ') := by sorry
