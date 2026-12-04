-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.IsPar.v_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:47:28.906226+00:00
-- url     : https://prove2.me/submissions/e295be06-c4d5-4fb3-bd45-85cd0c288139

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_14.hex_8c.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterCongrOfTame
import Theorems.hex_47.hex_6e.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_SmM_mul_int
import Theorems.hex_0e.hex_81.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_IntM_mul_sm
import Theorems.hex_b1.hex_e2.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_SmM_neg
import Theorems.hex_7a.hex_78.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_v_det_eq_one
import Theorems.hex_5f.hex_bc.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_intM_of_mem
import Theorems.hex_12.hex_21.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_bAA_mul
import Theorems.hex_75.hex_33.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_bDD_mul
import Theorems.hex_f6.hex_3e.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_bAA_one
import Theorems.hex_5a.hex_e6.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_bDD_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
variable {r c : ℕ} {J : Subgroup (GL (Fin (r + c)) (Cv v))}
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
namespace IsPar
theorem _root_.solution (hJ : IsPar v r c J) {k} (hk : k ∈ J) :
    Valued.v (bAA k.1).det = 1 ∧ Valued.v (bDD k.1).det = 1 := by
  have hi := intM_of_mem ((hJ _).1 (inv_mem hk)).1
  have h := intM_of_mem ((hJ _).1 hk).1
  have hs : SmM (bDA k.1) := ((hJ _).1 hk).2
  have e1 := bAA_mul (k⁻¹).1 k.1
  have e2 := bDD_mul k.1 (k⁻¹).1
  rw [Units.inv_mul, bAA_one] at e1
  rw [Units.mul_inv, bDD_one] at e2
  refine ⟨(v_det_eq_one (X := bAA (k⁻¹).1) (Y := bAA k.1) (fun i j => hi _ _)
      (fun i j => h _ _) ?_).2,
    (v_det_eq_one (X := bDD k.1) (Y := bDD (k⁻¹).1) (fun i j => h _ _)
      (fun i j => hi _ _) ?_).1⟩
  · rw [e1, sub_add_cancel_left]
    exact (IntM.mul_sm (fun i j => hi _ _) hs).neg
  · rw [e2, sub_add_cancel_right]
    exact (hs.mul_int fun i j => hi _ _).neg
end IsPar
end CompanionTheory.D.Upq.DoubleCosetLemmas
