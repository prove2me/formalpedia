-- Prove2me | solution 3 for PositivityTheory.Rg.Sw.LC.Basic.degree_mapDomain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:35:19.175113+00:00
-- url     : https://prove2.me/submissions/f85e354c-81b7-4ff6-8e7b-777e5fbabc72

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Finsupp.mapDomain; try unfold flp; try unfold degree; first | rfl | omega | ring | norm_num | simp_all | grind)
