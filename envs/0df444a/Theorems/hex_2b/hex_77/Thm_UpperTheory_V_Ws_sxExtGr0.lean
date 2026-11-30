-- Prove2me | Theorems.hex_2b.hex_77.Thm_UpperTheory_V_Ws_sxExtGr0
-- name    : UpperTheory.V.Ws.sxExtGr0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:41:21.144555+00:00
-- url     : https://prove2.me/theorems/2b772911-4c66-589c-a82f-d850a7234c93
-- title:
--   Ws: sx Ext Gr0
-- statement:
--   The Ws construction uses the sx Ext Gr0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdicExtensionMatrices/SxExtGr0.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdicExtensionMatrices/SxExtGr0.lean#L7-L25

import Definitions.hex_2e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_AdicContMap
import Definitions.hex_48.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_WPresMaximalIdealGrZeroEqSupSpanMonomials
import Definitions.hex_c6.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoExt
import Definitions.hex_ad.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_SxExtGr0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.sxExtGr0 :
    ∀ {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X] {R : Type} [CommRing R] [Algebra Λ R] [IsCO Λ R] (W : WPres Λ X R), (∀ s, W.z s ∈ maximalIdeal R) → ∀ [IsCO Λ (W.gr 0)] (R' : Type) [CommRing R'] [Algebra Λ R'] [IsCO Λ R'] (f f' : W.gr 0 →ₐ[Λ] R'), (∀ (b : W.gr 0) (n : W.σ →₀ ℕ), Finsupp.weight W.wt n = 0 → ((b : W.A) : R) = (n.prod fun s k => W.z s ^ k) → f b = f' b) → f = f' := by sorry
