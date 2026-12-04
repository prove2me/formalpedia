-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.wd_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:33:09.173801+00:00
-- url     : https://prove2.me/submissions/f32a6183-aafd-4a56-9adb-be9055b59f3a

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_66.hex_f1.Thm_GlobalTheory_CompanionTheory_AltForm_cp_add_left
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_49.hex_25.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_cp_right
import Theorems.hex_a0.hex_46.Thm_GlobalTheory_CompanionTheory_AltForm_wd_mem
import Theorems.hex_97.hex_19.Thm_GlobalTheory_CompanionTheory_AltForm_cob_swap_top
import Theorems.hex_63.hex_e1.Thm_GlobalTheory_CompanionTheory_AltForm_swap_castSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
variable {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
namespace GlobalTheory.CompanionTheory.AltForm
theorem _root_.solution (hF : IsFil Φ Fil) : ∀ (j : ℕ) (c : Fin (j + 1) → Co Φ.A 1), (∀ k, Coc Fil (c k)) → ∀ k : Fin j,
    Cob Fil (j + 1) (j + 1) (wd (j + 1) c + wd (j + 1) (c ∘ Equiv.swap k.castSucc k.succ))
  | 0, c, _, k => k.elim0
  | j + 1, c, hc, k => by
    induction k using Fin.lastCases with
    | last =>
      have e1 : ((c ∘ Equiv.swap (Fin.last j).castSucc (Fin.last j).succ) ∘ Fin.castSucc) ∘ Fin.castSucc =
          (c ∘ Fin.castSucc) ∘ Fin.castSucc := by
        funext i
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne]
        · exact fun h => (Fin.castSucc_lt_last i).ne (Fin.castSucc_injective _ h)
        · rw [Fin.succ_last]; exact (Fin.castSucc_lt_last _).ne
      have e2 : (c ∘ Equiv.swap (Fin.last j).castSucc (Fin.last j).succ) (Fin.last (j + 1)) = c (Fin.last j).castSucc := by
        simp only [Function.comp_apply]
        rw [← Fin.succ_last, Equiv.swap_apply_right]
      have e3 : (c ∘ Equiv.swap (Fin.last j).castSucc (Fin.last j).succ) (Fin.last j).castSucc = c (Fin.last (j + 1)) := by
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_left, Fin.succ_last]
      have w1 : wd (j + 1 + 1) (c ∘ Equiv.swap (Fin.last j).castSucc (Fin.last j).succ) =
          cp rfl (cp rfl (wd j ((c ∘ Fin.castSucc) ∘ Fin.castSucc)) (c (Fin.last (j + 1)))) (c (Fin.last j).castSucc) := by
        change cp rfl (cp rfl (wd j (((c ∘ Equiv.swap (Fin.last j).castSucc (Fin.last j).succ) ∘ Fin.castSucc) ∘ Fin.castSucc))
          ((c ∘ Equiv.swap (Fin.last j).castSucc (Fin.last j).succ) (Fin.last j).castSucc))
          ((c ∘ Equiv.swap (Fin.last j).castSucc (Fin.last j).succ) (Fin.last (j + 1))) = _
        rw [e1, e2, e3]
      rw [w1]
      obtain ⟨hu, hdu⟩ := wd_mem hF j ((c ∘ Fin.castSucc) ∘ Fin.castSucc) (fun k => hc _)
      exact cob_swap_top hF hu hdu (hc _) (hc _)
    | cast k' =>
      have e1 : (c ∘ Equiv.swap k'.castSucc.castSucc k'.castSucc.succ) ∘ Fin.castSucc =
          (c ∘ Fin.castSucc) ∘ Equiv.swap k'.castSucc k'.succ := by
        funext i
        simp only [Function.comp_apply]
        rw [swap_castSucc]
      have e2 : (c ∘ Equiv.swap k'.castSucc.castSucc k'.castSucc.succ) (Fin.last (j + 1)) = c (Fin.last (j + 1)) := by
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne]
        · exact (Fin.castSucc_lt_last _).ne'
        · rw [Fin.succ_castSucc]; exact (Fin.castSucc_lt_last _).ne'
      have w1 : wd (j + 1 + 1) (c ∘ Equiv.swap k'.castSucc.castSucc k'.castSucc.succ) =
          cp rfl (wd (j + 1) ((c ∘ Fin.castSucc) ∘ Equiv.swap k'.castSucc k'.succ)) (c (Fin.last (j + 1))) := by
        change cp rfl (wd (j + 1) ((c ∘ Equiv.swap k'.castSucc.castSucc k'.castSucc.succ) ∘ Fin.castSucc))
          ((c ∘ Equiv.swap k'.castSucc.castSucc k'.castSucc.succ) (Fin.last (j + 1))) = _
        rw [e1, e2]
      rw [w1]
      change Cob Fil (j + 1 + 1) (j + 1 + 1) (cp rfl (wd (j + 1) (c ∘ Fin.castSucc)) (c (Fin.last (j + 1))) + _)
      rw [← cp_add_left]
      exact Cob.cp_right (q := 1) hF rfl (solution hF j (c ∘ Fin.castSucc) (fun k => hc _) k') (hc _).1
        (by rw [(hc _).2]; exact In.zero)
end GlobalTheory.CompanionTheory.AltForm
