-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.CoreC.representing_monomial_mem_first_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T12:03:58.341799+00:00
-- url     : https://prove2.me/submissions/a2130e92-6a03-407e-8bd0-04dbdf339e44

import Definitions.hex_f9.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_XPderivMono
import Definitions.hex_bb.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_FunctionalRepresentationByContraction
import Theorems.hex_c8.hex_9b.Thm_PositivityTheory_Rg_Sw_LC_CoreC_mem_cand
import Theorems.hex_72.hex_34.Thm_PositivityTheory_Rg_Sw_LC_CoreC_monomial_mem_first_family

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finsupp
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
open PositivityTheory.Rg.Sw.LC.CoreC
open PositivityTheory.Rg.Sw G
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.LC.CoreC
theorem _root_.solution (ε : Fin m → Bool) (c : ℝ) (Λ : PX m n →ₗ[ℂ] ℂ) (s) : Bm ε c Λ s ∈ F1 ε := by
  unfold Bm
  split_ifs
  · exact Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (monomial_mem_first_family ε ((mem_cand ε _ t).mp ht).1 1)
  · exact Submodule.zero_mem _
end PositivityTheory.Rg.Sw.LC.CoreC
