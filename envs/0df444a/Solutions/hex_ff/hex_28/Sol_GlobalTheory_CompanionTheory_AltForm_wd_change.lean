-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.wd_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:59:59.812161+00:00
-- url     : https://prove2.me/submissions/86907297-45fb-4b9f-b74d-d298686dfc06

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_0f.hex_96.Thm_GlobalTheory_CompanionTheory_AltForm_cp_add_right
import Theorems.hex_24.hex_77.Thm_GlobalTheory_CompanionTheory_AltForm_cp_sub_left
import Theorems.hex_6b.hex_5e.Thm_GlobalTheory_CompanionTheory_AltForm_cp_zero_left
import Theorems.hex_76.hex_6c.Thm_GlobalTheory_CompanionTheory_AltForm_dd_cp
import Theorems.hex_02.hex_bb.Thm_GlobalTheory_CompanionTheory_AltForm_In_add
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_08.hex_aa.Thm_P2M_GlobalTheory_CompanionTheory_AltForm_In_mulc__ae8fb6f8f2a0
import Theorems.hex_6e.hex_f2.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_add
import Theorems.hex_af.hex_3b.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_of_dd
import Theorems.hex_49.hex_25.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_cp_right
import Theorems.hex_a0.hex_46.Thm_GlobalTheory_CompanionTheory_AltForm_wd_mem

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
theorem _root_.solution (hF : IsFil Φ Fil) : ∀ (j : ℕ) (c c' : Fin j → Co Φ.A 1) (b : Fin j → Co Φ.A 0), (∀ k, Coc Fil (c k)) →
    (∀ k, Coc Fil (c' k)) → (∀ k, In (Fil ((1 : ℕ) : ℤ)) (b k)) → (∀ k, c' k - c k = dd 0 (b k)) →
    Cob Fil j j (wd j c' - wd j c)
  | 0, c, c', b, _, _, _, _ => by
    change Cob Fil 0 0 (one - one)
    rw [sub_self]
    exact In.zero
  | j + 1, c, c', b, hc, hc', hb, hd => by
    obtain ⟨hu, hdu⟩ := wd_mem hF j (c ∘ Fin.castSucc) (fun k => hc _)
    have ih := solution hF j (c ∘ Fin.castSucc) (c' ∘ Fin.castSucc) (b ∘ Fin.castSucc) (fun k => hc _) (fun k => hc' _)
      (fun k => hb _) (fun k => hd _)
    have hz : j + 0 = j := rfl
    have e : wd (j + 1) c' - wd (j + 1) c = cp rfl (wd j (c' ∘ Fin.castSucc) - wd j (c ∘ Fin.castSucc)) (c' (Fin.last j)) +
        ((-1 : ℤ) ^ j) • dd j (cp hz (wd j (c ∘ Fin.castSucc)) (b (Fin.last j))) := by
      have e1 : c' (Fin.last j) = c (Fin.last j) + dd 0 (b (Fin.last j)) := by rw [← hd]; abel
      rw [dd_cp, hdu, cp_zero_left, zero_add, smul_smul, ← mul_pow]
      change cp rfl (wd j (c' ∘ Fin.castSucc)) (c' (Fin.last j)) - cp rfl (wd j (c ∘ Fin.castSucc)) (c (Fin.last j)) = _
      rw [cp_sub_left]
      nth_rewrite 3 [e1]
      rw [cp_add_right]
      simp
      abel
    rw [e]
    exact (Cob.cp_right (q := 1) hF rfl ih (hc' _).1 (by rw [(hc' _).2]; exact In.zero)).add
      (Cob.of_dd _ (In.mulc' hF hz hu (hb _) rfl))
end GlobalTheory.CompanionTheory.AltForm
