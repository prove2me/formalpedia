-- Prove2me | Theorems.hex_0e.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_part_cyclic_9d3b54374777
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_part_cyclic_9d3b54374777
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:46:44.027674+00:00
-- url     : https://prove2.me/theorems/0e11ddcd-3b6d-57f7-b755-ad92b2d63c2a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem SFree part cyclic 9d3b54374777: P2 M Ground Theory Heights  Heights Kleiman KHTheorem SFree part cyclic 9d3b54374777
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem SFree part cyclic 9d3b54374777 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem SFree part cyclic 9d3b54374777 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSFree.lean#L58-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSFree.lean#L58-L74

import Mathlib
import Definitions.hex_27.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeEmbedSt
import Definitions.hex_81.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeDecompSt
import Definitions.hex_95.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeIndepSt
import Definitions.hex_4e.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHCombContractSt
import Definitions.hex_78.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHCombCyclicSt
import Definitions.hex_08.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeBadFiniteSt
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_d8.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSFree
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KHFree
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremSFree
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_part_cyclic_9d3b54374777 (hC : KHCombContract.Statement) (hY : KHCombCyclic.Statement) (a : (Σ k, ι k) → ℤ) {n : ℕ}
    {g : CombC S (negSet a) n} (hg : combD S (negSet a) n g = 0) :
    ∃ s : S, g - s • singOne S (negSet a) n ∈ combB S (negSet a) n ∧ (s ≠ 0 → Bad a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremSFree».«part_cyclic» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_part_cyclic_9d3b54374777
