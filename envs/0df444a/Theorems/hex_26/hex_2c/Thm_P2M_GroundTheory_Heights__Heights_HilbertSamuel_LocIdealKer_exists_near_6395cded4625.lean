-- Prove2me | Theorems.hex_26.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocIdealKer_exists_near_6395cded4625
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocIdealKer_exists_near_6395cded4625
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:56:37.688945+00:00
-- url     : https://prove2.me/theorems/262c0e0c-2de1-5ed7-a255-659ed980ba65
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Loc Ideal Ker exists near 6395cded4625: P2 M Ground Theory Heights  Heights Hilbert Samuel Loc Ideal Ker exists near 6395cded4625
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Loc Ideal Ker exists near 6395cded4625 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Loc Ideal Ker exists near 6395cded4625 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocIdealKer.lean#L28-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocIdealKer.lean#L28-L89

import Mathlib
import Definitions.hex_3f.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocIdealKer
import Definitions.hex_92.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocIdealKer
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LocIdealKer
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {𝓜 : (K → ℤ) → Submodule S M}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocIdealKer_exists_near_6395cded4625 (h𝓜 : KH.IsMGraded S ι 𝓜) {P : Ideal (MRingOver S ι)} (hP : IsMultiHomogIdeal P)
    (D : K → ℤ) {x : M} (hx : x ∈ (P • ⊤ : Submodule (MRingOver S ι) M)) :
    ∃ y ∈ Submodule.span S (degProducts 𝓜 P D), x - y ∈ ⨆ (j) (_ : j ≠ D), 𝓜 j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LocIdealKer».«exists_near» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocIdealKer_exists_near_6395cded4625
