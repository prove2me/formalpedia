-- Prove2me | Theorems.hex_21.hex_55.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EuclideanSections_isBoundedH_mono_867fce8d6b3f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_EuclideanSections_isBoundedH_mono_867fce8d6b3f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:21:50.79912+00:00
-- url     : https://prove2.me/theorems/215530af-3c46-5cbd-b7fe-bf69a904abd2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Euclidean Sections is Bounded H mono 867fce8d6b3f: P2 M Ground Theory Heights  Heights Hilbert Samuel Euclidean Sections is Bounded H mono 867fce8d6b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Euclidean Sections is Bounded H mono 867fce8d6b3f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Euclidean Sections is Bounded H mono 867fce8d6b3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEuclideanSections.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEuclideanSections.lean#L35-L41

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_9c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSectionsPower
import Definitions.hex_93.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionsNonzero
import Definitions.hex_b0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSublatticeDegree
import Definitions.hex_b5.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEuclideanSections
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.EuclideanSections
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_EuclideanSections_isBoundedH_mono_867fce8d6b3f {P : Ideal (MRing ι)} {y : (Σ k, ι k) → Ω} {A : HermLine ι} {τ : ℕ} {s : Ω}
    {c c' : ℝ} (hs : IsBoundedH P y A τ c s) (hc : c ≤ c') : IsBoundedH P y A τ c' s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«EuclideanSections».«isBoundedH_mono» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_EuclideanSections_isBoundedH_mono_867fce8d6b3f
