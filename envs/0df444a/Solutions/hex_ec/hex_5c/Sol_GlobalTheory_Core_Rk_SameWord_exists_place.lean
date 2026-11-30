-- Prove2me | solution 1 for GlobalTheory.Core.Rk.SameWord.exists_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:20:38.459227+00:00
-- url     : https://prove2.me/submissions/6ab40b89-2181-4e96-abfa-d2ae2bab7867

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
namespace GlobalTheory.Core.Rk
namespace SameWord
theorem _root_.solution {D D' : D7} {u : D.what₂.Word} {u' : D'.what₂.Word} (h : SameWord D u D' u') (τ : D.what₂.Tau) :
    ∃ τ' : D'.what₂.Tau, HEq (D.eTau τ) (D'.eTau τ') ∧ HEq (D.hcW u τ) (D'.hcW u' τ') := by
  have key : ∀ (R R' : Ranks), R = R' → ∀ g : R.Psi, ∃ g' : R'.Psi, HEq g g' := by
    rintro R _ rfl g
    exact ⟨g, HEq.rfl⟩
  obtain ⟨g', hg⟩ := key _ _ h.host.R_eq (D.eTau τ)
  have e : HEq (D.eTau τ) (D'.eTau (D'.eTau.symm g')) := by rw [Equiv.apply_symm_apply]; exact hg
  exact ⟨_, e, h.hc_eq _ _ e⟩
end SameWord
end GlobalTheory.Core.Rk
