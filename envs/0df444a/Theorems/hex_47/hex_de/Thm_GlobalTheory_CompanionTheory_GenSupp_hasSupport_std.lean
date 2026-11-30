-- Prove2me | Theorems.hex_47.hex_de.Thm_GlobalTheory_CompanionTheory_GenSupp_hasSupport_std
-- name    : GlobalTheory.CompanionTheory.GenSupp.hasSupport_std
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:14:36.999583+00:00
-- url     : https://prove2.me/theorems/47de2d32-20f0-50ee-bf3b-e3715d998686
-- title:
--   Gen Supp: has Support std
-- statement:
--   The Gen Supp construction uses the has Support std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalSupportRealisedByProduct.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalSupportRealisedByProduct.lean#L10-L17

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_09.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiProdEquivStandardBlocksStatement
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_95.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSupportRealisedByProduct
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenSupp

theorem GlobalTheory.CompanionTheory.GenSupp.hasSupport_std : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) (s : Multiset (IrrGL k)), HasSupport π s → ∃ (h : ℕ) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N), Finset.univ.val.map x = s ∧ (∀ a, (x a).IsCusp) ∧ IsSubquotient π (prodIrr x hd) := by sorry
