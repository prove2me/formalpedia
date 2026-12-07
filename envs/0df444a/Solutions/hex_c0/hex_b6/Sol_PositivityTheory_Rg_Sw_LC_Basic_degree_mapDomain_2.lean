-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.LC.Basic.degree_mapDomain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:50.21432+00:00
-- url     : https://prove2.me/submissions/83177fcf-28ea-4ac4-9978-693c316f8b7e

import Definitions.hex_21.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_NullStableAlt
import Definitions.hex_3b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_MapDomainFlpFlp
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC PositivityTheory.Rg.Sw.LC.Basic
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
variable {m n : ℕ}
theorem solution (t : Ix m n →₀ ℕ) : (Finsupp.mapDomain flp t).degree = t.degree := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
