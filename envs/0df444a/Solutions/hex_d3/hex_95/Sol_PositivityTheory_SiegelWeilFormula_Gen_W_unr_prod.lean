-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Gen.W.unr_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:28:47.112326+00:00
-- url     : https://prove2.me/submissions/6ff7ad0d-f253-4d11-aead-81184f82f7a5

import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_7b.hex_65.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerHalf
import Definitions.hex_ff.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_UnrPDifferentiable
import Theorems.hex_68.hex_df.Thm_PositivityTheory_SiegelWeilFormula_Gen_W_euler_prod
import Theorems.hex_fa.hex_80.Thm_PositivityTheory_SiegelWeilFormula_Gen_W_norm_unit_pow
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_6c.hex_76.Thm_ReciprocityTheory_Cheb_summable_absNorm_rpow_ideal
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gen.W
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open scoped TensorProduct Matrix
namespace PositivityTheory.SiegelWeilFormula.Gen.W
theorem _root_.solution {F : Type} [Field F] [NumberField F] (n M : ℕ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (e : HeightOneSpectrum (𝓞 F) → ℤˣ) :
    ∃ D : ℂ → ℂ, DifferentiableOn ℂ D {z | 0 < z.re} ∧ ∀ z : ℂ, 0 < z.re →
      HasProd (fun v : ↥Sᶜ => unrP n M (e v) (Ideal.absNorm v.1.asIdeal) z) (D z) := by
  have key : ∀ i : Fin n, ∃ d : ℂ → ℂ, DifferentiableOn ℂ d {z | 0 < z.re} ∧ ∀ z : ℂ, 0 < z.re →
      HasProd (fun v : ↥Sᶜ => 1 - ((e v : ℤ) : ℂ) ^ (M + (i : ℕ)) * (Ideal.absNorm v.1.asIdeal : ℂ) ^
        (-(2 * z + n - (i : ℕ)))) (d z) := by
    intro i
    obtain ⟨d, hd, hp⟩ := euler_prod (ι := ↥Sᶜ) (fun v => Ideal.absNorm v.1.asIdeal)
      (fun v => NumberField.HeightOneSpectrum.one_lt_absNorm v.1)
      (fun s hs => (ReciprocityTheory.Cheb.summable_absNorm_rpow_ideal F hs).comp_injective
        (HeightOneSpectrum.asIdeal_injective.comp Subtype.val_injective))
      (fun v => ((e v : ℤ) : ℂ) ^ (M + (i : ℕ))) (fun v => norm_unit_pow _ _) (n - 1 - i)
    refine ⟨d, hd, fun z hz => ?_⟩
    convert hp z hz using 4 with v
    have hi : (n - 1 - (i : ℕ) + 1 : ℕ) = n - i := by omega
    rw [hi, Nat.cast_sub i.2.le]
    ring_nf
  choose d hd hp using key
  refine ⟨fun z => ∏ i, d i z, DifferentiableOn.fun_finsetProd fun i _ => hd i, fun z hz => ?_⟩
  exact hasProd_prod fun i _ => hp i z hz
end PositivityTheory.SiegelWeilFormula.Gen.W
