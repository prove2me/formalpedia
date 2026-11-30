-- Prove2me | Theorems.hex_2b.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsBoundedH_mono_e24ad60e265e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsBoundedH_mono_e24ad60e265e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:22:39.946168+00:00
-- url     : https://prove2.me/theorems/2b88ec43-6a34-5653-8012-f5770edcb721
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Is Bounded H mono e24ad60e265e: P2 M Ground Theory Heights  Heights Hilbert Samuel Is Bounded H mono e24ad60e265e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Is Bounded H mono e24ad60e265e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Is Bounded H mono e24ad60e265e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnipotentCharacter.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnipotentCharacter.lean#L18-L24

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_77.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLatticeCount
import Definitions.hex_aa.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallBallVolume
import Definitions.hex_4e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnipotentCharacter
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics Module
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {P : Ideal (MRing ι)} {y : (Σ k, ι k) → Ω} {A : HermLine ι} {τ : ℕ} {s : Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsBoundedH_mono_e24ad60e265e {c c' : ℝ} (hs : IsBoundedH P y A τ c s) (hc : c ≤ c') :
    IsBoundedH P y A τ c' s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«IsBoundedH».«mono» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsBoundedH_mono_e24ad60e265e
