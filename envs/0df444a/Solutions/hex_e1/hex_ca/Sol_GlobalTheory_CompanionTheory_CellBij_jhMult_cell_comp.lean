-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellBij.jhMult_cell_comp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:44:01.759292+00:00
-- url     : https://prove2.me/submissions/387c931f-0dac-4bcc-a55b-0d1588e3d28a

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_46.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeMatrixPermutationEquivsExist
import Theorems.hex_c2.hex_4e.Thm_GlobalTheory_CompanionTheory_CellBij_cell_bij
import Theorems.hex_56.hex_8a.Thm_GlobalTheory_CompanionTheory_CellBij_isIrreducible_piTensor
import Theorems.hex_b3.hex_50.Thm_GlobalTheory_CompanionTheory_CellBij_jhMult_of_nonempty
import Theorems.hex_9f.hex_07.Thm_GlobalTheory_SmGL_jhMult_self
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellBij
set_option synthInstance.maxHeartbeats 400000
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {l c : ℕ} (x : Fin l → IrrGL k)
    (e : Fin c ≃ Fin l)
    (b : SizeMatrix (fun i => Fin (x i).1) (fun j => Fin (x (e j)).1))
    (hb : ∀ i j, b.1 i j = if e j = i then (x i).1 else 0) :
    ∃ (f : ∀ i, (Σ j, Fin (b.1 i j)) ≃ Fin (x i).1) (g : ∀ j, (Σ i, Fin (b.1 i j)) ≃ Fin (x (e j)).1),
      jhMult (piTensor fun j => (x (e j)).rep) (cellFunctor f g (piTensor fun i => (x i).rep)) = 1 := by
  have T4 := @cell_bij k _ _ _ _ (Fin l) (Fin c) _ _ _ _ e (fun i => (x i).1)
    (fun i => (x i).2.rep.V) _ _ (fun i => (x i).rep) (fun i => (x i).2.rep.smooth) b hb
  obtain ⟨f, hf⟩ := T4
  obtain ⟨g, hg⟩ := hf
  refine ⟨f, g, ?_⟩
  have h1 := jhMult_self (isIrreducible_piTensor hA fun j => x (e j))
  have h2 := jhMult_of_nonempty (piTensor fun j => (x (e j)).rep) hg
  exact h2.trans h1
