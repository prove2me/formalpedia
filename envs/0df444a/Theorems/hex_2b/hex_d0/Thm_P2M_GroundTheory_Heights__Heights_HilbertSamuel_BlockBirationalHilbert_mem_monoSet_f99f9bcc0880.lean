-- Prove2me | Theorems.hex_2b.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_mem_monoSet_f99f9bcc0880
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_mem_monoSet_f99f9bcc0880
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:10:54.6155+00:00
-- url     : https://prove2.me/theorems/2bd0da6e-bc48-5a18-b2b5-37550b781625
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert mem mono Set f99f9bcc0880: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert mem mono Set f99f9bcc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert mem mono Set f99f9bcc0880 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Birational Hilbert mem mono Set f99f9bcc0880 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHeightsirationalHilb.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHeightsirationalHilb.lean#L51-L57

import Mathlib
import Definitions.hex_2e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHeightsirationalHilb
import Definitions.hex_90.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbFnValueSpan
import Definitions.hex_a9.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHeightsirationalHilb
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockBirationalHilbert
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_mem_monoSet_f99f9bcc0880 {a : K → ℕ} {γ : (Σ k, ι k) →₀ ℕ} : γ ∈ monoSet a ↔ blockSum γ = a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockBirationalHilbert».«mem_monoSet» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockBirationalHilbert_mem_monoSet_f99f9bcc0880
