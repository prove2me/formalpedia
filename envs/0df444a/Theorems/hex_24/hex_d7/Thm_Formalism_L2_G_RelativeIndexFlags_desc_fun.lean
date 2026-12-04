-- Prove2me | Theorems.hex_24.hex_d7.Thm_Formalism_L2_G_RelativeIndexFlags_desc_fun
-- name    : Formalism.L2.G.RelativeIndexFlags.desc_fun
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:27:31.381654+00:00
-- url     : https://prove2.me/theorems/24d7157c-be8d-5952-bbd7-5332c41cda5a
-- title:
--   Relative Index Flags: desc fun
-- statement:
--   The Relative Index Flags construction uses the desc fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/CoreDesc.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/CoreDesc.lean#L13-L25

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_69.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_CoreDesc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
variable {LL Kf ι : Type} [Field LL] [Field Kf] [Algebra LL Kf]

theorem Formalism.L2.G.RelativeIndexFlags.desc_fun (ℓ : Kf →ₗ[LL] LL) (t : Finset (MvPolynomial ι LL)) (c : MvPolynomial ι LL → Kf) (c0 : Kf)
    (Q : MvPolynomial ι LL)
    (h : ∑ x ∈ t, C (c x) * map (algebraMap LL Kf) x = C c0 * map (algebraMap LL Kf) Q) :
    ∑ x ∈ t, ℓ (c x) • x = ℓ c0 • Q := by sorry
