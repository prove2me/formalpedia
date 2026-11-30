-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitRank.finrank_eq_prod_of_nonempty_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:27:35.888126+00:00
-- url     : https://prove2.me/submissions/786379c9-f3b0-4e13-be09-98e921e5e244

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_f2.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankEqProdOfNonemptyEquiv
import Theorems.hex_35.hex_ce.Thm_GlobalTheory_CompanionTheory_WhitRank_finrank_piTensorProduct_eq_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitRank
namespace GlobalTheory.CompanionTheory.WhitRank
theorem _root_.solution {ι A : Type} [Fintype ι] [AddCommGroup A] [Module ℂ A] (E : ι → Type)
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] (e : Nonempty (A ≃ₗ[ℂ] ⨂[ℂ] i, E i)) :
    Module.finrank ℂ A = ∏ i, Module.finrank ℂ (E i) := by
  obtain ⟨f⟩ := e
  rw [f.finrank_eq, finrank_piTensorProduct_eq_prod]
end GlobalTheory.CompanionTheory.WhitRank
