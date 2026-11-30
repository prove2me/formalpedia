-- Prove2me | solution 1 for GlobalTheory.T.diagonal_torus_commutative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:06:14.861144+00:00
-- url     : https://prove2.me/submissions/59c3cc07-3abb-4937-ab25-fc0e474c39eb

import Mathlib
import Definitions.hex_a8.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalTorusCommutative
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_89.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalTorusCommutativeStatement
import Theorems.hex_66.hex_f4.Thm_GlobalTheory_CompanionTheory_LbElem_TorComm_tor_comm_and_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ (N : ℕ), (∀ a ∈ PositivityTheory.Lbc.Tor k N, ∀ b ∈ PositivityTheory.Lbc.Tor k N, a * b = b * a) ∧ ∀ x : GL (Fin N) k, x ∈ PositivityTheory.Lbc.Tor k N ↔ ∀ i j : Fin N, i ≠ j → (x : Matrix (Fin N) (Fin N) k) i j = 0 := by
  first | exact @GlobalTheory.CompanionTheory.LbElem.TorComm.tor_comm_and_mem_iff | exact GlobalTheory.CompanionTheory.LbElem.TorComm.tor_comm_and_mem_iff | (intros; apply GlobalTheory.CompanionTheory.LbElem.TorComm.tor_comm_and_mem_iff <;> assumption)
end _root_.GlobalTheory.T
