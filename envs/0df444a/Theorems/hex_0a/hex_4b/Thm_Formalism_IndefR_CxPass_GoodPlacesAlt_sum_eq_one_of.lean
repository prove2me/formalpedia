-- Prove2me | Theorems.hex_0a.hex_4b.Thm_Formalism_IndefR_CxPass_GoodPlacesAlt_sum_eq_one_of
-- name    : Formalism.IndefR.CxPass.GoodPlacesAlt.sum_eq_one_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:34:57.151655+00:00
-- url     : https://prove2.me/theorems/0a4bdabf-8ee9-5b81-8c62-14986153a8a3
-- title:
--   Good Places Alt: sum eq one of
-- statement:
--   The Good Places Alt construction uses the sum eq one of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassGood.lean#L51-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassGood.lean#L51-L66

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4f.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.IndefR.CxPass.GoodPlacesAlt
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]

theorem Formalism.IndefR.CxPass.GoodPlacesAlt.sum_eq_one_of {E : Type} [AddCommGroup E] [Module ℂ E] (σ : K →+* ℂ) {n : ℕ}
    (f : (Fin n → ℂ) →ₗ[ℂ] E) (hf : Function.Injective f) (ρ : G → Matrix (Fin n) (Fin n) K)
    (act : G → E →ₗ[ℂ] E) (hρ : ∀ g x, f (cpt σ (ρ g *ᵥ x)) = act g (f (cpt σ x)))
    (c : G → K) (hfix : ∀ x, ∑ g, σ (c g) • act g (f (cpt σ x)) = f (cpt σ x)) :
    ∑ g, c g • ρ g = 1 := by sorry
