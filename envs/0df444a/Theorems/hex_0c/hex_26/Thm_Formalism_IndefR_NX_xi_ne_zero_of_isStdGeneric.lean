-- Prove2me | Theorems.hex_0c.hex_26.Thm_Formalism_IndefR_NX_xi_ne_zero_of_isStdGeneric
-- name    : Formalism.IndefR.NX.xi_ne_zero_of_isStdGeneric
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:14:45.699807+00:00
-- url     : https://prove2.me/theorems/0c26b449-860c-5677-8496-ff704bca0f3b
-- title:
--   NX: xi ne zero of is Std Generic
-- statement:
--   The NX construction uses the xi ne zero of is Std Generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L96-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L96-L105

import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {ι : Type} [Fintype ι] (p : ι → ℕ) (r : ℕ)
variable {p r}

theorem Formalism.IndefR.NX.xi_ne_zero_of_isStdGeneric [DecidableEq ι] {K : Type} [Field K] {S : Subgroup (GProd p r)}
    (hS : S = Uup p r) (ψ : S →* Kˣ) (hg : IsStdGeneric p r ψ) (ξ : ∀ x, ZMod (p x))
    (θ : ∀ x, Multiplicative (ZMod (p x)) →* Kˣ) (hψ : ∀ u : S, ψ u = stdVal p r (thXi p ξ θ) u)
    (hr : 2 ≤ r) (hp : ∀ x, NeZero (p x)) (x : ι) : ξ x ≠ 0 := by sorry
