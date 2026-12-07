-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EGlue.red_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:46:03.18716+00:00
-- url     : https://prove2.me/submissions/ccb28d17-2a74-49f3-a9e4-2521548ecac1

import Mathlib
import Definitions.hex_01.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TreeParts
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Theorems.hex_a1.hex_36.Thm_GlobalTheory_CompanionTheory_EGlue_rank_pos_of_leaves

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {a b : ℕ}
namespace GlobalTheory.CompanionTheory.EGlue
theorem _root_.solution {Q : ∀ M : ℕ, Submodule ℂ (Sm E M) → Prop} : ∀ {N : ℕ} {t : Tr E N},
    t.AllLeaves (fun M V => 0 < M ∧ Q M V) → Red t := by
  intro N t
  induction t with
  | leaf V z => exact fun _ => trivial
  | node t₁ t₂ i₁ i₂ => exact fun h => ⟨rank_pos_of_leaves h.1, rank_pos_of_leaves h.2, i₁ h.1, i₂ h.2⟩
end GlobalTheory.CompanionTheory.EGlue
