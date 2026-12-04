-- Prove2me | solution 1 for GlobalTheory.GenusSelfDual.exists_inv_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:36:53.500151+00:00
-- url     : https://prove2.me/submissions/ae2e2748-1319-4bf5-a199-7c12d03e0cf1

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdmissibleHarmonicLattice
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Theorems.hex_65.hex_4e.Thm_GlobalTheory_PrimeElement_isUnit_algebraMap_iff
import Theorems.hex_1d.hex_cc.Thm_GlobalTheory_SelfDualGenus_isIntegral_of_mem_locOrder
import Theorems.hex_99.hex_df.Thm_GlobalTheory_SelfDualGenus_isUnit_algebraMap_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusSelfDual
open NumberField IsDedekindDomain Polynomial
open scoped Matrix
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus IsLocalRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
namespace GlobalTheory.GenusSelfDual
theorem _root_.solution {p : ℕ} (hp : (p : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal) (z : LocAlg v)
    (hz : z ∈ locOrder v) : ∃ w ∈ locOrder v, (1 + p • z) * w = 1 := by
  haveI : Algebra.IsIntegral (v.adicCompletionIntegers (maximalRealSubfield E)) (locOrder v) :=
    ⟨fun x => (isIntegral_algHom_iff (locOrder v).val Subtype.val_injective).1 (isIntegral_of_mem_locOrder v x.2)⟩
  have : IsUnit (1 + p • (⟨z, hz⟩ : locOrder v)) := by
    by_contra h
    obtain ⟨m, hm, h⟩ := exists_max_ideal_of_mem_nonunits h
    have h1 := eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (R := v.adicCompletionIntegers (maximalRealSubfield E)) m)
    have h2 : (p : v.adicCompletionIntegers (maximalRealSubfield E)) ∈ maximalIdeal _ := by
      rw [mem_maximalIdeal, mem_nonunits_iff, ← map_natCast (algebraMap (𝓞 (maximalRealSubfield E)) _),
        isUnit_algebraMap_iff]
      exact fun h => h hp
    rw [← h1, Ideal.mem_comap, map_natCast] at h2
    rw [nsmul_eq_mul] at h
    exact hm.ne_top ((Ideal.eq_top_iff_one _).2 ((Ideal.add_mem_iff_left _ (m.mul_mem_right _ h2)).1 h))
  obtain ⟨w, hw⟩ := this.exists_right_inv
  exact ⟨w, w.2, congrArg Subtype.val hw⟩
end GlobalTheory.GenusSelfDual
