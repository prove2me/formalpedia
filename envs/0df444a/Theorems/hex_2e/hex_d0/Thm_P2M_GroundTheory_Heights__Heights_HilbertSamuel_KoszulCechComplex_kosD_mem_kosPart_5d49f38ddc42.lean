-- Prove2me | Theorems.hex_2e.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_mem_kosPart_5d49f38ddc42
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_mem_kosPart_5d49f38ddc42
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:24.684389+00:00
-- url     : https://prove2.me/theorems/2ed028d2-2a5b-54f1-9053-50ebf4c981ba
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos D mem kos Part 5d49f38ddc42: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos D mem kos Part 5d49f3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos D mem kos Part 5d49f38ddc42 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex kos D mem kos Part 5d49f38ddc42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L265-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L265-L291

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_mem_kosPart_5d49f38ddc42 {V : Ideal (MRingOver S ι)} {α : K → ℤ} {R : ℕ}
    {z : Fin R → KH.CechC S ι (MRingOver S ι ⧸ V) 0} (hz : ∀ j, z j ∈ KH.cechZc ι (KH.quotPart S V) α 0)
    (c : K → ℤ) (p n : ℕ) (φ : KosC S ι V R (p + 1) n) (hφ : φ ∈ kosPart S ι V R α c (p + 1) n) :
    kosD z p n φ ∈ kosPart S ι V R α c p n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechComplex».«kosD_mem_kosPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_mem_kosPart_5d49f38ddc42
