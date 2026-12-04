-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.wd_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:33:06.280273+00:00
-- url     : https://prove2.me/submissions/d2bbeabc-2e73-4727-9ba1-de96eee3c342

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_49.hex_25.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_cp_right
import Theorems.hex_a0.hex_46.Thm_GlobalTheory_CompanionTheory_AltForm_wd_mem
import Theorems.hex_2e.hex_4b.Thm_GlobalTheory_CompanionTheory_AltForm_cob_sq_top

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
    c k.castSucc = c k.succ → Cob Fil (j + 1) (j + 1) (wd (j + 1) c)
  | 0, c, _, k, _ => k.elim0
  | j + 1, c, hc, k, hk => by
    induction k using Fin.lastCases with
    | last =>
      rw [Fin.succ_last] at hk
      have w1 : wd (j + 1 + 1) c =
          cp rfl (cp rfl (wd j ((c ∘ Fin.castSucc) ∘ Fin.castSucc)) (c (Fin.last j).castSucc)) (c (Fin.last j).castSucc) := by
        change cp rfl (cp rfl (wd j ((c ∘ Fin.castSucc) ∘ Fin.castSucc)) (c (Fin.last j).castSucc)) (c (Fin.last (j + 1))) = _
        rw [← hk]
      rw [w1]
      obtain ⟨hu, hdu⟩ := wd_mem hF j ((c ∘ Fin.castSucc) ∘ Fin.castSucc) (fun k => hc _)
      exact cob_sq_top hF hu hdu (hc _)
    | cast k' =>
      exact Cob.cp_right (q := 1) hF rfl (solution hF j (c ∘ Fin.castSucc) (fun k => hc _) k'
        (by simp only [Function.comp_apply]; rw [hk, Fin.succ_castSucc])) (hc _).1
        (by rw [(hc _).2]; exact In.zero)
end GlobalTheory.CompanionTheory.AltForm
