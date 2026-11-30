-- Prove2me | solution 1 for GlobalTheory.CNorm.np_of_finrank_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:26:47.13047+00:00
-- url     : https://prove2.me/submissions/c96be9a0-ed66-439d-a89e-5b94537fe6cb

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_84.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfFinrankTwo
import Theorems.hex_ba.hex_74.Thm_GlobalTheory_CNorm_exists_basis_one_sqrt_of_finrank_two
import Theorems.hex_38.hex_df.Thm_GlobalTheory_CNorm_TNorm_exists_sq_sub
import Theorems.hex_1b.hex_e1.Thm_GlobalTheory_Published_norm_of_basis_one_sqrt
import Theorems.hex_4d.hex_45.Thm_GlobalTheory_QNorm_hasseNormSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm
namespace GlobalTheory.CNorm
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], Module.finrank F E = 2 → NP F E := by
  intro F E _ _ _ _ _ h x hx hloc
  obtain ⟨e, δ, hδ, h0, h1⟩ := exists_basis_one_sqrt_of_finrank_two h
  obtain ⟨a, b, hab⟩ := GlobalTheory.QNorm.hasseNormSt F δ x hδ hx
    (fun σ => @TNorm.exists_sq_sub F E _ _ _ e h0 δ h1 ℝ _ σ.toAlgebra x (hloc.2 σ.toAlgebra))
    (fun v => TNorm.exists_sq_sub e h0 h1 _ (hloc.1 v))
  exact ⟨_, (GlobalTheory.Published.norm_of_basis_one_sqrt e h0 δ h1 a b).trans hab.symm⟩
end GlobalTheory.CNorm
