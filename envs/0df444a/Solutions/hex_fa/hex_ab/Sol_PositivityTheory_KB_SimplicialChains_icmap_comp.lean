-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.icmap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:58.945031+00:00
-- url     : https://prove2.me/submissions/84c1fcf1-bdf0-4e9b-beed-4eccf13e786a

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
import Theorems.hex_ae.hex_8d.Thm_PositivityTheory_KB_SimplicialChains_icmap_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {G : Type} [Group G]
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution {H K : Type} [Group H] [Group K] (f : G →* H) (g : H →* K) (m : ℕ) (z : HC G m) :
    icmap (g.comp f) m z = icmap g m (icmap f m z) := by
  refine eq_of_single (icmap (g.comp f) m) (icmap g m ∘ₗ icmap f m) (fun x => ?_) z
  simp only [LinearMap.comp_apply, icmap_single, MonoidHom.comp_apply]
end PositivityTheory.KB.SimplicialChains
