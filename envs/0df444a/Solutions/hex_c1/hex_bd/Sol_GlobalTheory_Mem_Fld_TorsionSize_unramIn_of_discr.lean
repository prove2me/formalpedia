-- Prove2me | solution 1 for GlobalTheory.Mem.Fld.TorsionSize.unramIn_of_discr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:42:41.50248+00:00
-- url     : https://prove2.me/submissions/2f16860c-c228-49fa-bfc9-be9872ab8d7d

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_ab.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorsionParamLattice
import Definitions.hex_95.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscFieldEqTorsionField
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramInIffDifferentIdealEqTop
import Definitions.hex_c9.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AbelianUnramIn
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsRayIntermediateField
import Definitions.hex_b7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsImagQuadraticHost
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_73.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LogRootDiscrLeOfNatCastMemDifferentIdeal
import Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
import Definitions.hex_74.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeDvdNatCastMem
import Definitions.hex_93.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FieldDatumSizeLogDiscriminant
import Theorems.hex_56.hex_97.Thm_GlobalTheory_Mem_Fld_TorsionSize_exists_prime_dvd_mem
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_04.hex_39.Thm_GlobalTheory_UnramDiscr_not_dvd_iff_inertia
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.Fld.TorsionSize
namespace GlobalTheory.Mem.Fld.TorsionSize
theorem _root_.solution (H M : Type) [Field H] [NumberField H] [Field M] [NumberField M]
    [Algebra H M] [IsGalois H M] (n : ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∣ (discr M).natAbs → p ∣ n)
    (𝔭 : HeightOneSpectrum (𝓞 H)) (hn : (n : 𝓞 H) ∉ 𝔭.asIdeal) : UnramIn M 𝔭 := by
  rintro σ ⟨P, hP, hPo, hσ⟩
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot P
  have hnd : ¬ P ∣ differentIdeal (𝓞 H) (𝓞 M) := by
    intro hd
    have h1 : Ideal.absNorm P ∣ (discr M).natAbs := by
      rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow H (𝓞 H) M (𝓞 M)]
      exact (map_dvd Ideal.absNorm hd).mul_right _
    obtain ⟨p, hp, hpd, hpP⟩ := exists_prime_dvd_mem P (Ideal.absNorm P)
      (by rwa [Ne, Ideal.absNorm_eq_zero_iff]) (Ideal.absNorm_mem P)
    obtain ⟨k, hk⟩ := h p hp (hpd.trans h1)
    apply hn
    rw [hPo.over, Ideal.mem_comap, map_natCast, hk, Nat.cast_mul]
    exact P.mul_mem_right _ hpP
  have hI := (GlobalTheory.UnramDiscr.not_dvd_iff_inertia H M P hP0).1 hnd
  have : σ ∈ Ideal.inertia Gal(M/H) P := fun x => hσ x
  rw [hI] at this
  exact Subgroup.mem_bot.1 this
end GlobalTheory.Mem.Fld.TorsionSize
