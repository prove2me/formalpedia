-- Prove2me | solution 1 for GlobalTheory.ClassFin.cf_of_isQGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:27:22.729549+00:00
-- url     : https://prove2.me/submissions/ebc70165-78a9-4d15-aa3b-d2aed85a8434

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_8e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosureOfAutStableSLGroupStatement
import Definitions.hex_a2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatIdempotentBlockDiagPartKillsSpanStatement
import Definitions.hex_b4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAutStableSLMatrixGroupImageBlockDiagPartStatement
import Definitions.hex_a2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinrankSpanBlockDiagPartImageLtStatement
import Definitions.hex_67.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasFiniteAdelicDoubleCosetsOfBlockDiagPartImageStatement
import Definitions.hex_ef.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ClassFinitenessCompletelyReducibleStatement
import Definitions.hex_3b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteAdelicDoubleCosetsOfRationalSLSubgroup
import Theorems.hex_ee.hex_68.Thm_GlobalTheory_ClassFin_cf_congr_of_vanI_eq
import Theorems.hex_a9.hex_cd.Thm_GlobalTheory_T_classFiniteness_completelyReducible
import Theorems.hex_31.hex_0c.Thm_GlobalTheory_T_exists_rat_idempotent_blockDiagPart_kills_span
import Theorems.hex_c3.hex_ae.Thm_GlobalTheory_T_finrank_span_blockDiagPart_image_lt
import Theorems.hex_48.hex_f7.Thm_GlobalTheory_T_hasFiniteAdelicDoubleCosets_of_blockDiagPart_image
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_T_isAutStableSLMatrixGroup_image_blockDiagPart
import Theorems.hex_82.hex_a1.Thm_GlobalTheory_T_ratZariskiClosure_of_autStable_SL_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
namespace GlobalTheory.ClassFin
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (R : Type) [CommRing R] [Algebra ℚ R] (R₀ : Subring R), IsQGroup Γ → AdelicPair R R₀ → CF Γ R R₀ := by
  intro ι _ _

  suffices H : ∀ n : ℕ, ∀ (Γ : Set (Matrix ι ι ℂ)), Module.finrank ℂ (Submodule.span ℂ Γ) = n →
      ∀ (R : Type) [CommRing R] [Algebra ℚ R] (R₀ : Subring R), IsQGroup Γ → AdelicPair R R₀ → CF Γ R R₀ by
    intro Γ R _ _ R₀ hQ hA
    exact H _ Γ rfl R R₀ hQ hA
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Γ hn R _ _ R₀ hQ hA
    by_cases hS : SS Γ
    · exact GlobalTheory.T.classFiniteness_completelyReducible ι Γ R R₀ hQ hS hA
    · obtain ⟨e, he, hup, a, ha, ha0, hblk⟩ := GlobalTheory.T.exists_rat_idempotent_blockDiagPart_kills_span ι Γ hQ.toIsPre hS

      have hPre : IsPre (blk e '' Γ) := GlobalTheory.T.isAutStableSLMatrixGroup_image_blockDiagPart ι Γ e hQ.toIsPre he hup
      obtain ⟨hQ', hvan, hspan⟩ := GlobalTheory.T.ratZariskiClosure_of_autStable_SL_group ι (blk e '' Γ) hPre
      have hlt := GlobalTheory.T.finrank_span_blockDiagPart_image_lt ι Γ e a ha ha0 hblk
      have hcl : CF (pts (blk e '' Γ) ℂ) R R₀ :=
        ih _ (by rw [← hn, hspan]; exact hlt) _ rfl R R₀ hQ' hA
      have hblkCF : CF (blk e '' Γ) R R₀ := (cf_congr_of_vanI_eq hvan R R₀).mp hcl
      exact GlobalTheory.T.hasFiniteAdelicDoubleCosets_of_blockDiagPart_image ι Γ e R R₀ hQ he hup hA hblkCF
end GlobalTheory.ClassFin
