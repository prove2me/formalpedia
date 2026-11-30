-- Prove2me | Theorems.hex_39.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_single_sum_zsmul_692c0fcaefbc
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_single_sum_zsmul_692c0fcaefbc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:49:22.193349+00:00
-- url     : https://prove2.me/theorems/39c35363-4d67-456a-9d83-1d830f59b238
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman single sum zsmul 692c0fcaefbc: P2 M Ground Theory Heights  Heights Kleiman single sum zsmul 692c0fcaefbc
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman single sum zsmul 692c0fcaefbc construction uses the P2 M Ground Theory Heights  Heights Kleiman single sum zsmul 692c0fcaefbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L99-L103

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise AddMonoidAlgebra
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {r : ℕ}
variable (η : Fin (r + 1) → Ω) (M₀ : FinGradedSub (S := S) (x := x) Ω) (n : ℕ) (c : ℤ)
variable {G B : SubSystem S x Ω} (hG : ∀ I, M₀.tilde 0 I = G.sub I)
  (hB : ∀ I, Submodule.span (chartRing S x I) (Set.range η) = B.sub I)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_single_sum_zsmul_692c0fcaefbc {ι : Type*} (s : Finset ι) (a : ι → ℤ) (v : ι → Ω) (k : ℤ × ℤ) :
    single k (∑ j ∈ s, a j • v j) = ∑ j ∈ s, a j • single k (v j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«single_sum_zsmul» := P2M_GroundTheory_Heights__Heights_Kleiman_single_sum_zsmul_692c0fcaefbc
