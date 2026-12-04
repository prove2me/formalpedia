-- Prove2me | Theorems.hex_17.hex_59.Thm_PositivityTheory_Sph_sum_eq_cosT
-- name    : PositivityTheory.Sph.sum_eq_cosT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:49:18.71612+00:00
-- url     : https://prove2.me/theorems/1759c3a9-1e66-551d-ae8f-84914e4b56f4
-- title:
--   Sph: sum eq cos T
-- statement:
--   The Sph construction uses the sum eq cos T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L167-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L167-L226

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
variable {G : Type} [Group G]

theorem PositivityTheory.Sph.sum_eq_cosT {U K P : Subgroup G} (hKU : K ≤ U) (hPU : P ≤ U) (hIw : ∀ g ∈ U, ∃ p ∈ P, ∃ k ∈ K, g = p * k)
    {h : G} (hh : h ∈ U) (hfin : (conjInf K h).relIndex K ≠ 0) {φ : G → ℂ} (hr : ∀ g ∈ U, ∀ k ∈ K, φ (g * k) = φ g) :
    (cosT P K h).Finite ∧
      ∑ᶠ q : K ⧸ (conjInf K h).subgroupOf K, φ (((Quotient.out q : K) : G) * h) = ∑ᶠ d ∈ cosT P K h, φ (Quotient.out d) := by sorry
