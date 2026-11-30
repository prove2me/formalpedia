-- Prove2me | solution 1 for GlobalTheory.FlagBasis.GramLift.flagVec_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:14:10.687672+00:00
-- url     : https://prove2.me/submissions/ab38ab22-7b19-4eb1-bb7e-7565631a1328

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation
import Theorems.hex_99.hex_d7.Thm_GlobalTheory_FlagBasis_GramLift_Z_symm
import Theorems.hex_2a.hex_e1.Thm_GlobalTheory_FlagBasis_GramLift_Z_symm_sub
import Theorems.hex_13.hex_d7.Thm_GlobalTheory_FlagBasis_GramLift_Z_sub_zero
import Theorems.hex_b3.hex_d4.Thm_GlobalTheory_FlagBasis_GramLift_Z_addR
import Theorems.hex_ef.hex_13.Thm_GlobalTheory_FlagBasis_GramLift_idem_sum
import Theorems.hex_61.hex_f8.Thm_GlobalTheory_FlagBasis_GramLift_middle
import Theorems.hex_f1.hex_73.Thm_GlobalTheory_FlagBasis_GramLift_flagVec_cases
import Theorems.hex_d6.hex_e1.Thm_GlobalTheory_FlagBasis_GramLift_flagGram_zero
import Theorems.hex_a3.hex_07.Thm_GlobalTheory_FlagBasis_GramLift_flagGram_neg
import Theorems.hex_e4.hex_8e.Thm_GlobalTheory_FlagBasis_GramLift_flagGram_ite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.GramLift
open Formalism.L2.SG.Pf.unitaryCongruence
variable {I : AutInst} {g : ℕ} {ρ k : ℕ} {e0 f0 : Fin ρ → VA I} {z0 : VA I} {bw bwd : Fin k → VA I} {ew : (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)}
namespace GlobalTheory.FlagBasis.GramLift
theorem _root_.solution (hR : IsRefFrame I g e0 f0 z0 bw bwd ew) {n : ℕ} (hn : n = 2 * ρ + k + 1) (i j : Fin n) :
    ZMod' I g (hA I (flagVec e0 f0 z0 bw bwd i.val) (flagVec e0 f0 z0 bw bwd j.val) - flagGram (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) n ρ k i j) := by
  obtain ⟨⟨hef, hz, hb⟩, hgram, ⟨hzz, hez⟩, hW, ⟨hid, horth, hint, hfull⟩, ⟨hbw, hbwd⟩, hdual, -⟩ := hR
  have hsum := idem_sum I g hz hzz hint hfull
  have hec : ∀ a m, ZMod' I g (hA I (e0 a) (bw m + bwd m.rev)) := fun a m =>
    Z_addR I g ((hW m).2.2 a).1 ((hW m.rev).2.2 a).2.2.1
  have hfc : ∀ a m, ZMod' I g (hA I (f0 a) (bw m + bwd m.rev)) := fun a m =>
    Z_addR I g ((hW m).2.2 a).2.1 ((hW m.rev).2.2 a).2.2.2
  have hzc : ∀ m, ZMod' I g (hA I z0 (bw m + bwd m.rev)) := fun m =>
    Z_addR I g (hW m).1 (hW m.rev).2.1
  have hi0 : i.val < 2 * ρ + k + 1 := hn ▸ i.isLt
  have hj0 : j.val < 2 * ρ + k + 1 := hn ▸ j.isLt
  rcases flagVec_cases e0 f0 z0 bw bwd i hi0 with ⟨a, hi, hd, hv⟩ | ⟨a, hi, hd, hv⟩ | ⟨hi, hd, hv⟩ | ⟨a, hi, hd, hv⟩ <;>
    rcases flagVec_cases e0 f0 z0 bw bwd j hj0 with ⟨b, hj, -, hw⟩ | ⟨b, hj, -, hw⟩ | ⟨hj, -, hw⟩ | ⟨b, hj, -, hw⟩ <;>
    rw [hv, hw]
  · rw [flagGram_zero (by omega)]; exact Z_sub_zero I g (hgram a b).1
  · rw [flagGram_zero (by omega)]; exact Z_sub_zero I g (hec a b)
  · rw [flagGram_zero (by omega)]; exact Z_sub_zero I g (hez a).1
  · rw [flagGram_ite (p := a = b) (by rw [Fin.ext_iff]; omega) (by omega)]; exact (hgram a b).2.2
  · rw [flagGram_zero (by omega)]; exact Z_sub_zero I g (Z_symm I g (hec b a))
  · rw [flagGram_ite (p := b = a.rev) (by rw [Fin.ext_iff, Fin.val_rev]; omega) (by omega)]
    exact middle I g horth hbw hbwd hdual hsum a b
  · rw [flagGram_zero (by omega)]; exact Z_sub_zero I g (Z_symm I g (hzc a))
  · rw [flagGram_zero (by omega)]; exact Z_sub_zero I g (Z_symm I g (hfc b a))
  · rw [flagGram_zero (by omega)]; exact Z_sub_zero I g (Z_symm I g (hez b).1)
  · rw [flagGram_zero (by omega)]; exact Z_sub_zero I g (hzc b)
  · rw [flagGram_neg (by omega) hi, sub_neg_eq_add]; exact hzz
  · rw [flagGram_zero (by omega)]; exact Z_sub_zero I g (Z_symm I g (hez b).2)
  · rw [flagGram_ite (p := b = a) (by rw [Fin.ext_iff]; omega) (by omega)]
    have h := Z_symm_sub I g (hgram b a).2.2
    rwa [apply_ite (sigA I), map_one, map_zero] at h
  · rw [flagGram_zero (by omega)]; exact Z_sub_zero I g (hfc a b)
  · rw [flagGram_zero (by omega)]; exact Z_sub_zero I g (hez a).2
  · rw [flagGram_zero (by omega)]; exact Z_sub_zero I g (hgram a b).2.1
end GlobalTheory.FlagBasis.GramLift
