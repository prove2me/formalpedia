-- Prove2me | Theorems.hex_44.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_generatesOn_mul_2e66cd12a8ae
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_generatesOn_mul_2e66cd12a8ae
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:16.625979+00:00
-- url     : https://prove2.me/theorems/44be61a3-d210-5c59-840f-a374fa066ed1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist generates On mul 2e66cd12a8ae: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist generates On mul 2e66cd12a8ae
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist generates On mul 2e66cd12a8ae construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist generates On mul 2e66cd12a8ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L49-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L49-L74

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
import Definitions.hex_90.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBoundedMul
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenTwist
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_generatesOn_mul_2e66cd12a8ae (y : (Σ k, ι k) → Ω) {a b : K → ℤ} {n m : ℕ} {w : Fin n → Ω} {v : Fin m → Ω}
    (hw : KH.GeneratesOn y a w) (hv : KH.GeneratesOn y b v) :
    KH.GeneratesOn y (a + b)
      (fun j : Fin (n * m) => w (finProdFinEquiv.symm j).1 * v (finProdFinEquiv.symm j).2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenTwist».«generatesOn_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_generatesOn_mul_2e66cd12a8ae
