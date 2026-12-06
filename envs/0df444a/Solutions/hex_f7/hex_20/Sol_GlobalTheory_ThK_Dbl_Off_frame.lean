-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Off.frame
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:23:27.347849+00:00
-- url     : https://prove2.me/submissions/159524ae-ee33-4248-8dba-6d4c74222f51

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
import Theorems.hex_55.hex_ed.Thm_GlobalTheory_ThK_Dbl_Off_mm
import Theorems.hex_48.hex_93.Thm_GlobalTheory_ThK_Dbl_incM_conj
import Theorems.hex_82.hex_42.Thm_GlobalTheory_ThK_Dbl_incM_diag
import Theorems.hex_0d.hex_38.Thm_GlobalTheory_ThK_Dbl_incM_inj
import Theorems.hex_5b.hex_8f.Thm_GlobalTheory_ThK_Dbl_incM_mul
import Theorems.hex_1f.hex_76.Thm_GlobalTheory_WeilM_isLagr_diagCols

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
open GlobalTheory.ThK.Dbl.Off
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
variable {C : Matrix (Fin n) (Fin n) E} {m : UA σ Y.J}
theorem solution {γ : G2 σ Y} (hγ : γ ∈ rat2 σ Y) : ∃ A B : Matrix (Fin n) (Fin n) E,
    mat2 γ * dC n (AE F E) = fromRows (incM F A) (incM F B) ∧ Aᵀ * Y.J * A.map σ = Bᵀ * Y.J * B.map σ := by
  obtain ⟨g, hg⟩ := hγ
  have e : mat2 γ = incM F g.1 := (congrArg Units.val hg).symm
  have u : g.1ᵀ * dbl Y.J * g.1.map σ = dbl Y.J := incM_inj (F := F) (by
    have : (mat2 γ)ᵀ * dbl (incM F Y.J) * (mat2 γ).map (cA σ) = dbl (incM F Y.J) := γ.2
    rw [e, incM_conj] at this
    have d : incM F (dbl Y.J) = dbl (incM F Y.J) := by simp [incM, dbl, fromBlocks_map, Matrix.map_neg]
    rw [incM_mul, incM_mul, d]; exact this)
  obtain ⟨A, B, hAB⟩ : ∃ A B, g.1 * dC n E = fromRows A B := ⟨_, _, (fromRows_toRows _).symm⟩
  refine ⟨A, B, by rw [e, ← incM_diag, ← incM_mul, hAB]; exact fromRows_map _ _ _, ?_⟩
  have : (g.1 * dC n E)ᵀ * dbl Y.J * (g.1 * dC n E).map σ = 0 := by
    calc _ = (dC n E)ᵀ * (g.1ᵀ * dbl Y.J * g.1.map σ) * (dC n E).map σ := by simp only [mm, transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [u]; exact (isLagr_diagCols σ Y.J).1
  rw [hAB] at this
  simpa [dbl, transpose_fromRows, fromRows_map, fromCols_mul_fromBlocks, fromCols_mul_fromRows, ← sub_eq_add_neg, sub_eq_zero] using this
