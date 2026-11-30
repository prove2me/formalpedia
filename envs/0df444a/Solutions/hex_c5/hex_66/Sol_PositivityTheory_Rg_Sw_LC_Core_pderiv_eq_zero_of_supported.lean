-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.Core.pderiv_eq_zero_of_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T11:44:39.940833+00:00
-- url     : https://prove2.me/submissions/d8fa71f3-6605-4e69-9787-70a77dbd8cd2

import Definitions.hex_62.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_FformSmulRight
import Definitions.hex_a0.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_AdjoinFirstOperatorsPreservesFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC PositivityTheory.Rg.Sw.LC.Core
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.LC.Core
theorem _root_.solution {S : Set (Fin m × Fin n × Bool)} {g : PX m n} (hg : g ∈ supported ℂ S)
    {k : Fin m × Fin n × Bool} (hk : k ∉ S) : pderiv k g = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  exact hk ((mem_supported.mp hg) h)
end PositivityTheory.Rg.Sw.LC.Core
