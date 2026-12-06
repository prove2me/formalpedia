-- Prove2me | solution 1 for GlobalTheory.ToricRational.exists_isRecMap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:36:31.008927+00:00
-- url     : https://prove2.me/submissions/d25ea1f4-6db3-416c-9a76-87814255394e

import Mathlib
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsValueTiedOfIsToricElt
import Definitions.hex_02.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactorsStatement
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLNeZeroNat
import Definitions.hex_1e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCMValueHeckeCharacterAuxiliarySetOfEmpty
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_e2.hex_90.Thm_GlobalTheory_CMVal_OrderUnits_finPart_eq_one_of_level
import Theorems.hex_d9.hex_94.Thm_GlobalTheory_CMVal_finPart_mul_inf
import Theorems.hex_38.hex_d1.Thm_GlobalTheory_CMVal_finPart_unifAt
import Theorems.hex_1f.hex_94.Thm_GlobalTheory_HeckeGal_toAb_surjective
import Theorems.hex_88.hex_7f.Thm_GlobalTheory_ToricDistribution_Corr_pow
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_87.hex_c4.Thm_GlobalTheory_ToricDistribution_exists_corr
import Theorems.hex_3d.hex_65.Thm_GlobalTheory_ToricDistribution_exists_exponent
import Theorems.hex_43.hex_78.Thm_GlobalTheory_ToricDistribution_inf_of_pow
import Theorems.hex_42.hex_84.Thm_GlobalTheory_ToricDistribution_levelLe_one_of_pow
import Theorems.hex_d4.hex_80.Thm_GlobalTheory_ToricDistribution_liftOpen_toAb
import Theorems.hex_ca.hex_9e.Thm_GlobalTheory_ToricDistribution_trivOnF_of_corr
import Theorems.hex_37.hex_70.Thm_GlobalTheory_ToricDistribution_unrAt_of_corr
import Theorems.hex_c8.hex_eb.Thm_GlobalTheory_ToricRational_eq_one_of_chars
import Theorems.hex_fc.hex_7c.Thm_GlobalTheory_ToricRational_finPart_of_isUnitOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom GlobalTheory.ToricDistribution
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (lamF upIdele)
open GlobalTheory GlobalTheory.ToricRational
attribute [local instance 10000] GlobalTheory.GalChar.isTorsionFree_field
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
theorem solution (hA : GlobalTheory.Published.GlobalArtinReciprocity) {i : X.Tw} {Q : Finset (HeightOneSpectrum (𝓞 D.host.E))}
    (hQ : BlochKatoReduction.Gen.QOk X i Q) (𝔣 : Ideal (OF D.host.E)) :
    ∃ π : PicO (condQ 𝔣 (belowSet Q)) →* X.RCG i Q, IsRecMap X i Q π ∧
      ∀ y, IsUnitOver (X.l i) y → π (QuotientGroup.mk y) = 1 := by
  classical
  have : IsCMField D.host.E := D.host.isCMField_hostE
  obtain ⟨art, ha⟩ := hA D.host.E N.Om
  let θ : (Af D.host.E)ˣ →* X.RCG i Q := (liftOpen (X.art i Q) (X.art_cont i Q)).comp (art.comp (finIdele D.host.E))
  have key : ∀ r : X.RCG i Q →* ℂˣ, ∃ ξ, Corr art (r.comp (X.art i Q)) ξ ∧ ∀ y, r (θ y) = finPart ξ y := fun r => by
    obtain ⟨ξ, hξ⟩ := exists_corr (r := r.comp (X.art i Q)) ha
      (Subgroup.isOpen_mono (fun g hg => by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hg, map_one]) (X.art_cont i Q))
    refine ⟨ξ, hξ, fun y => ?_⟩
    obtain ⟨σ, hσ⟩ := toAb_surjective (art (finIdele D.host.E y))
    show r (liftOpen _ (X.art_cont i Q) (art (finIdele D.host.E y))) = _
    rw [← hσ, liftOpen_toAb]
    exact (hξ _ σ hσ.symm).symm
  have hQl : ∀ P : HeightOneSpectrum (𝓞 D.host.E), ((X.l i : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal → P ∉ Q := fun P hP h =>
    Finset.disjoint_left.1 hQ.2.1 h (X.twistExcludedPlaces_contains_residueChar i hP)
  obtain ⟨n, hn⟩ := exists_exponent X i Q
  have hk : princ ⊔ hatOUnits (condQ 𝔣 (belowSet Q)) ≤ θ.ker := by
    refine sup_le ?_ fun u hu => eq_one_of_chars (Ω := ℂ) fun r => ?_
    · rintro _ ⟨k, rfl⟩
      refine eq_one_of_chars (Ω := ℂ) fun r => ?_
      obtain ⟨ξ, hξ, e⟩ := key r
      have hp := hξ.pow (m := X.l i ^ n) fun σ => by rw [MonoidHom.comp_apply, ← map_pow, hn, map_one]
      have := finPart_mul_inf ξ k
      rwa [inf_of_pow (pow_ne_zero n (X.lPrime i).out.ne_zero) hp, mul_one, ← e] at this
    · obtain ⟨ξ, hξ, e⟩ := key r
      have hp := hξ.pow (m := X.l i ^ n) fun σ => by rw [MonoidHom.comp_apply, ← map_pow, hn, map_one]
      rw [e]
      refine OrderUnits.finPart_eq_one_of_level (trivOnF_of_corr ha hξ) (fun v => ?_) hu
      by_cases hv : v ∈ belowSet Q
      · refine ⟨1, ?_, fun P hP => ?_⟩
        · rw [pow_one]
          exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun q : HeightOneSpectrum (OF D.host.E) => q.asIdeal) hv) _
        · by_cases hPl : ((X.l i : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal
          · exact fun x hx _ => unrAt_of_corr ha hξ (hQl P hPl) x hx
          · exact levelLe_one_of_pow (X.lPrime i).out hp hPl
      · exact ⟨0, by simp, fun P hP x hx _ => unrAt_of_corr ha hξ
          (fun hm => hv (Finset.mem_image.2 ⟨P, hm, HeightOneSpectrum.ext hP⟩)) x hx⟩
  refine ⟨QuotientGroup.lift _ θ hk, fun P _ hP σ hσ => ?_, fun y hy => eq_one_of_chars (Ω := ℂ) fun r => ?_⟩
  · rw [eq_inv_iff_mul_eq_one]
    refine eq_one_of_chars (Ω := ℂ) fun r => ?_
    obtain ⟨ξ, hξ, e⟩ := key r
    rw [map_mul, QuotientGroup.lift_mk, e, finPart_unifAt, hξ.val ha (N.plOm.2 P) (unrAt_of_corr ha hξ hP) hσ]
    exact inv_mul_cancel _
  · obtain ⟨ξ, hξ, e⟩ := key r
    rw [QuotientGroup.lift_mk, e]
    exact finPart_of_isUnitOver (fun P hP => unrAt_of_corr ha hξ (hQl P hP)) hy
