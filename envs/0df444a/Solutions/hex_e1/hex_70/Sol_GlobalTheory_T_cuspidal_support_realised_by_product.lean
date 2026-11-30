-- Prove2me | solution 1 for GlobalTheory.T.cuspidal_support_realised_by_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:22:04.118132+00:00
-- url     : https://prove2.me/submissions/18227900-36a7-4f92-bdc5-aa3d4dfa278d

import Mathlib
import Definitions.hex_95.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSupportRealisedByProduct
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_09.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiProdEquivStandardBlocksStatement
import Definitions.hex_7f.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSupportRealisedByProductStatement
import Theorems.hex_47.hex_de.Thm_GlobalTheory_CompanionTheory_GenSupp_hasSupport_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) (s : Multiset (IrrGL k)), HasSupport π s → ∃ (h : ℕ) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N), Finset.univ.val.map x = s ∧ (∀ a, (x a).IsCusp) ∧ IsSubquotient π (prodIrr x hd) := by
  first | exact @GlobalTheory.CompanionTheory.GenSupp.hasSupport_std | exact GlobalTheory.CompanionTheory.GenSupp.hasSupport_std | (intros; apply GlobalTheory.CompanionTheory.GenSupp.hasSupport_std <;> assumption)
end _root_.GlobalTheory.T
