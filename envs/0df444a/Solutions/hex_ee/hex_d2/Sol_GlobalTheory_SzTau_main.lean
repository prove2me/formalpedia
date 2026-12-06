-- Prove2me | solution 1 for GlobalTheory.SzTau.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:44:19.518013+00:00
-- url     : https://prove2.me/submissions/3307004b-cccd-48a6-9dda-056ea88e773d

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_58.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JTEqAndPowTwelveEqDD
import Definitions.hex_2e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneityOfIsTauOfStatement
import Definitions.hex_11.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImagQuadIntegerLatticeMulStableISqrtStatement
import Definitions.hex_a1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralJInvariantOfComplexMultiplicationStatement
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenominatorBoundWeierstrassCmTorsionStatement
import Definitions.hex_cd.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinWeierstrassValuesLatticeTauStatement
import Definitions.hex_fa.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastBasicPropertiesStatement
import Definitions.hex_b7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOfLatticeTauLatticeMembership
import Definitions.hex_fe.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCastMulTorsMemLatticeIff
import Definitions.hex_bc.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestLast
import Theorems.hex_5b.hex_96.Thm_GlobalTheory_ArithThreeInert_main
import Theorems.hex_47.hex_87.Thm_GlobalTheory_CMSize_main
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_53.hex_1a.Thm_GlobalTheory_IntLatMul_main
import Theorems.hex_5d.hex_e1.Thm_GlobalTheory_IsogFormula_main
import Theorems.hex_ad.hex_63.Thm_GlobalTheory_JInt_main
import Theorems.hex_77.hex_c3.Thm_GlobalTheory_QFam_pow_twelve_eq_DD
import Theorems.hex_36.hex_69.Thm_GlobalTheory_SzMult_main
import Theorems.hex_1b.hex_e9.Thm_GlobalTheory_SzRamified_main
import Theorems.hex_9c.hex_19.Thm_GlobalTheory_SzRules_main
import Theorems.hex_50.hex_bb.Thm_GlobalTheory_T_algebraicValuationAtLeast_basic_properties
import Theorems.hex_e9.hex_36.Thm_GlobalTheory_T_denominator_bound_weierstrass_cm_torsion
import Theorems.hex_9c.hex_b6.Thm_GlobalTheory_T_eisensteinWeierstrass_values_lattice_tau
import Theorems.hex_33.hex_4b.Thm_GlobalTheory_T_imagQuadIntegerLattice_mulStable_I_sqrt
import Theorems.hex_c7.hex_63.Thm_GlobalTheory_T_isIntegral_jInvariant_of_complexMultiplication
import Theorems.hex_8f.hex_91.Thm_GlobalTheory_T_weierstrassP_homogeneity_of_isTauOf
import Theorems.hex_f6.hex_d5.Thm_GlobalTheory_TauSmul_main
import Theorems.hex_9c.hex_0a.Thm_GlobalTheory_WpFam_AddCharZMod_main
import Theorems.hex_95.hex_60.Thm_GlobalTheory_WpFam_DerivExpansion_main
import Theorems.hex_a8.hex_cc.Thm_GlobalTheory_WpFam_ExpP_main
import Theorems.hex_b0.hex_fa.Thm_GlobalTheory_WpFam_ExpansionB_main
import Theorems.hex_7f.hex_c1.Thm_GlobalTheory_WpFam_LatConst_main
import Theorems.hex_cc.hex_8e.Thm_GlobalTheory_WpFam_LatTorsVal_main
import Theorems.hex_c0.hex_8b.Thm_GlobalTheory_WpFam_RowsSummed_main
import Theorems.hex_72.hex_a2.Thm_GlobalTheory_WpFam_TauVal_main
import Theorems.hex_4a.hex_87.Thm_GlobalTheory_WpFam_TorsMem_main
import Theorems.hex_25.hex_60.Thm_GlobalTheory_WpFam_natCast_mul_tors_mem_lattice_iff
import Theorems.hex_2c.hex_1c.Thm_GlobalTheory_WpInt_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open NumberField GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F
open GlobalTheory.CMVal GlobalTheory.HeckeGal
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.SzTau
namespace GlobalTheory.SzTau
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (lam : algebraicClosure ℚ ℂ →+* ℂ_[l]) (d : ℕ) (Λ : PeriodPair) (c Ω : ℂ) (τ : ℍ), d.Prime → 4 < d → GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds.IsIntLattice d Λ → IsTauOf Λ c τ → Ω ^ 12 = latDisc Λ → (Ω * c / (2 * Real.pi * Complex.I)) ^ 12 = DD τ ∧ Sz l lam 0 (jT τ) ∧ ∀ (N : ℕ) [NeZero N] (M : ℕ) (x : Fin 2 → ZMod N), ¬ l ∣ M → M • x = 0 → x ≠ 0 → Sz l lam (if l = 2 then (if d % 4 = 3 then 1 else 2) else if l = d then 1 / 2 else 0) ((G2s τ / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 + wp N x τ) / (Ω * c / (2 * Real.pi * Complex.I)) ^ 2) := by
  intro l hl lam d Λ c Ω τ hd h4 hΛ hτ hΩ
  obtain ⟨hst, him⟩ := GlobalTheory.T.imagQuadIntegerLattice_mulStable_I_sqrt d Λ hd.pos hΛ
  refine ⟨GlobalTheory.QFam.pow_twelve_eq_DD Λ c τ hτ Ω hΩ, ?_, ?_⟩
  · refine (GlobalTheory.T.algebraicValuationAtLeast_basic_properties l lam).1 1 (jT τ) hl.out.not_dvd_one ?_
    rw [Nat.cast_one, one_mul]
    exact GlobalTheory.T.isIntegral_jInvariant_of_complexMultiplication Λ c τ _ hτ hst him
  · intro N _ M x hM hx hx0
    obtain ⟨h1, h2⟩ := GlobalTheory.T.eisensteinWeierstrass_values_lattice_tau Λ c Ω τ hτ
    rw [add_div, h1, (h2 N x).1, ← add_div]
    have hh := (GlobalTheory.T.weierstrassP_homogeneity_of_isTauOf Λ c τ hτ).1
    refine GlobalTheory.T.denominator_bound_weierstrass_cm_torsion l lam d Λ Ω _ M hd h4 hst hΩ hM ?_ ?_
    · rw [hh, (GlobalTheory.WpFam.TorsMem.main N τ).2.2.1 x]
      exact hx0
    · rw [mul_left_comm, hh]
      exact (GlobalTheory.WpFam.natCast_mul_tors_mem_lattice_iff N τ M x).2 hx
end GlobalTheory.SzTau
