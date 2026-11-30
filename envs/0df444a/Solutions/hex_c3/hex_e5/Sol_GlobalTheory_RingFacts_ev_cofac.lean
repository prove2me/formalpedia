-- Prove2me | solution 1 for GlobalTheory.RingFacts.ev_cofac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:43:02.934444+00:00
-- url     : https://prove2.me/submissions/9d381a16-ad43-4a6c-844f-a3980dac4bd7

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_50.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootProdLinearFactorsStructure
import Theorems.hex_2a.hex_aa.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MultiplicationKernelIdentity_ev_lin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.RingFacts
variable {O : Type} [CommRing O] {S : Type} [Fintype S] [DecidableEq S]
namespace GlobalTheory.RingFacts
theorem _root_.solution (a : S → O) (τ : S) :
    ev a τ (cofac a τ) = ∏ s ∈ Finset.univ.erase τ, (a τ - a s) := by
  rw [cofac, map_prod]
  exact Finset.prod_congr rfl fun s _ => ev_lin a τ s
end GlobalTheory.RingFacts
