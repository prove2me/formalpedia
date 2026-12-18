-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FUMulPf.dc_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:27:19.895035+00:00
-- url     : https://prove2.me/submissions/8f480153-c9e0-4077-9896-f5e908f396a6

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_85.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_a8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VLtOneOfOrdLEqOne
import Definitions.hex_0a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteUnitaryMultiplication
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FUMulPf
variable {H : Type} [Group H] {I B M : Subgroup H}
namespace GlobalTheory.CompanionTheory.FUMulPf
theorem _root_.solution (hF : Fac I B M) {t t' : H} (ht : Dom I B M t) (ht' : Dom I B M t') {z z' : H}
    (hz : ∃ x ∈ I, ∃ c ∈ I, z = x * t * c) (hz' : ∃ x ∈ I, ∃ c ∈ I, z' = x * t' * c) :
    ∃ x ∈ I, ∃ c ∈ I, z * z' = x * (t * t') * c := by
  obtain ⟨a, ha, c, hc, rfl⟩ := hz
  obtain ⟨a', ha', c', hc', rfl⟩ := hz'
  obtain ⟨p, hp, m, hm, e⟩ := hF.2 (c * a') (I.mul_mem hc ha')
  refine ⟨a * (t * p * t⁻¹), I.mul_mem ha (ht.2.1 p hp).1, (t'⁻¹ * m * t') * c',
    I.mul_mem (hF.1 (ht'.2.2 m hm)) hc', ?_⟩
  calc a * t * c * (a' * t' * c') = a * t * (c * a') * t' * c' := by group
    _ = _ := by rw [e]; group
end GlobalTheory.CompanionTheory.FUMulPf
