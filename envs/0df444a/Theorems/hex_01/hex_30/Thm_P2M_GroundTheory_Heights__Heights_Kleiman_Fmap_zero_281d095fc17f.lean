-- Prove2me | Theorems.hex_01.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_zero_281d095fc17f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_zero_281d095fc17f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:52:10.011707+00:00
-- url     : https://prove2.me/theorems/013076b9-6dfb-4cdd-b9a6-c34c4cb90e0c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Fmap zero 281d095fc17f: P2 M Ground Theory Heights  Heights Kleiman Fmap zero 281d095fc17f
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Fmap zero 281d095fc17f construction uses the P2 M Ground Theory Heights  Heights Kleiman Fmap zero 281d095fc17f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L141-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSplitCech.lean#L141-L146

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_zero_281d095fc17f (i : ℕ) : Fmap η M₀ n c hG hB i 0 = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«Fmap_zero» := P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_zero_281d095fc17f
