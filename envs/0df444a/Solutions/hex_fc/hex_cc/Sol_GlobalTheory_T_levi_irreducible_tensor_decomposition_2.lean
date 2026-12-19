-- Prove2me | solution 2 for GlobalTheory.T.levi_irreducible_tensor_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:32:52.17576+00:00
-- url     : https://prove2.me/submissions/0c1f87d4-c239-4b31-afbb-9dc06aa8ecde

import Mathlib
import Definitions.hex_4a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecomposition
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_8b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecompositionStatement
import Theorems.hex_b0.hex_ba.Thm_GlobalTheory_CompanionTheory_LeviTensor_nonempty_equiv_piTensor
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {s : ℕ} (d : Fin s → ℕ) (τ : IrrRep (Levi k fun a => Fin (d a))), ∃ σ : ∀ a, IrrCl (GL (Fin (d a)) k), Nonempty (τ.ρ.Equiv (piTensor fun a => (σ a).rep.ρ)) := by
  first | exact @GlobalTheory.CompanionTheory.LeviTensor.nonempty_equiv_piTensor | exact GlobalTheory.CompanionTheory.LeviTensor.nonempty_equiv_piTensor | (intros; apply GlobalTheory.CompanionTheory.LeviTensor.nonempty_equiv_piTensor <;> assumption)
end _root_.GlobalTheory.T
