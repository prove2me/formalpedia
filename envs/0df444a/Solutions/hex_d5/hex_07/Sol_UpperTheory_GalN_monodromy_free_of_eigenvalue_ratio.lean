-- Prove2me | solution 1 for UpperTheory.GalN.monodromy_free_of_eigenvalue_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:25:16.765643+00:00
-- url     : https://prove2.me/submissions/934f261b-a1ac-47ae-a87c-09d3b3e01c23

import Definitions.hex_e0.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_61.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleWdEigenEqualNorm
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedDirectSum
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Definitions.hex_ce.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_MonodromyFreeOfEigenvalueRatio
import Theorems.hex_cc.hex_05.Thm_Formalism_CyclotomicNorms_PrismSpan_semisimple
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fa.hex_a6.Thm_GlobalTheory_CompanionTheory_TempRes_iSup_eigenspace_eq_top
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_83.hex_60.Thm_GlobalTheory_GalOfCusp_IsAttached_frob
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.GalN
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
namespace UpperTheory.GalN
theorem _root_.solution {x : WD h}
    (hx : ∀ α ∈ x.eig (frob h), ∀ β ∈ x.eig (frob h), ‖α‖ < ((normV w : ℕ) : ℝ) * ‖β‖) : x.mono0 := by
  induction x using WD.ind with
  | hP n a =>
    rw [WD.monodromyZero_ofWeilDeligneRepClass_iff]
    have hm : ∀ {β : ℂ} {v : Fin n → ℂ}, v ≠ 0 → a.ρ (frob h) v = β • v → β ∈ (WD.mk a).eig (frob h) := fun hv e => by
      rw [WD.eig_mk, mem_roots (LinearMap.charpoly_monic _).ne_zero, ← End.hasEigenvalue_iff_isRoot_charpoly]
      exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 e, hv⟩
    refine LinearMap.ker_eq_top.1 (top_le_iff.1 ?_)
    rw [← (a.semisimple (frob h)).iSup_eigenspace_eq_top]
    refine iSup_le fun β v hv => ?_
    by_contra h0
    have hv0 : v ≠ 0 := by rintro rfl; exact h0 (map_zero _)
    have e := End.mem_eigenspace_iff.1 hv
    have := hx (((normV w : ℕ) : ℂ) * β) (hm h0 (by rw [a.comm_apply, e, map_smul, smul_smul, deg_frob, zpow_one])) β (hm hv0 e)
    rw [norm_mul, Complex.norm_natCast] at this
    exact lt_irrefl _ this
end UpperTheory.GalN
