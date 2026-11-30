-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.ColStep.Conj.conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T14:11:10.133941+00:00
-- url     : https://prove2.me/submissions/cc09ead0-acfc-424b-8968-9d16d5726248

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_c3.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColGeR
import Definitions.hex_57.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerBlockEmbeddingConj
import Theorems.hex_b2.hex_66.Thm_GlobalTheory_CompanionTheory_TyFin_ColStep_Conj_conj_apply_ge
import Theorems.hex_2d.hex_da.Thm_GlobalTheory_CompanionTheory_TyFin_ColStep_Conj_conj_apply_lt
import Theorems.hex_4a.hex_0d.Thm_GlobalTheory_CompanionTheory_TyFin_ColStep_Conj_col_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin GlobalTheory.CompanionTheory.TyFin.ColStep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin GlobalTheory.CompanionTheory.TyFin.ColStep GlobalTheory.CompanionTheory.TyFin.ColStep.Conj
variable {K : Type} [Field K]
namespace GlobalTheory.CompanionTheory.TyFin.ColStep.Conj
theorem _root_.solution {d j : ℕ} (hj : j ≤ d) (g : GL (Fin j) K) (h : GL (Fin d) K)
    (h1 : (h : Matrix (Fin d) (Fin d) K) = blkEmb K d j (g : Matrix (Fin j) (Fin j) K))
    (h2 : ((h⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) =
      blkEmb K d j ((g⁻¹ : GL (Fin j) K) : Matrix (Fin j) (Fin j) K))
    {u : GL (Fin d) K} (hu : u ∈ patSet K (colGe d j)) :
    h * u * h⁻¹ ∈ patSet K (colGe d j) := by
  have hgg : (g : Matrix (Fin j) (Fin j) K) * ((g⁻¹ : GL (Fin j) K) : Matrix (Fin j) (Fin j) K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have key : ((h * u * h⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) =
      blkEmb K d j (g : Matrix (Fin j) (Fin j) K) * (u : Matrix (Fin d) (Fin d) K) *
        blkEmb K d j ((g⁻¹ : GL (Fin j) K) : Matrix (Fin j) (Fin j) K) := by
    rw [Units.val_mul, Units.val_mul, h1, h2]
  intro i l
  rw [key]
  by_cases hl : (l : ℕ) < j
  · rw [conj_apply_lt hj _ _ hgg _ (fun a b hb => col_lt hu a b hb) i l hl]
    exact ⟨fun e => if_pos e, fun e _ => if_neg e⟩
  · have hl' : j ≤ (l : ℕ) := not_lt.1 hl
    rw [conj_apply_ge hj _ _ _ i l hl']
    constructor
    · intro e
      have hi : ¬ (i : ℕ) < j := by rw [e]; exact hl
      rw [dif_neg hi]
      exact (hu i l).1 e
    · intro e hc
      have hlt : ¬ i < l := fun q => hc ⟨q, hl'⟩
      have hi : ¬ (i : ℕ) < j := fun q => hlt (by
        rw [Fin.lt_def]; omega)
      rw [dif_neg hi]
      exact (hu i l).2 e (fun c => hlt c.1)
end GlobalTheory.CompanionTheory.TyFin.ColStep.Conj
