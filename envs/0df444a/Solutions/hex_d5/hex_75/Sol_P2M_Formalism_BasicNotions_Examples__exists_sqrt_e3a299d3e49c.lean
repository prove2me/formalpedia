-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__exists_sqrt_e3a299d3e49c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:02:50.348045+00:00
-- url     : https://prove2.me/submissions/13894082-d165-4f90-902f-1acb7dfb79b9

import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c



set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain HeightOneSpectrum WithZero ValuativeRel Formalism.MainNotions.S.Loc
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (sig : E →ₐ[F] E) (hsig : ∀ x, sig (sig x) = x) (h2 : Module.finrank F E = 2)
  (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (g d : ℕ) (hg : g.Prime) (hg2 : g ≠ 2) (hgv : (g : 𝓞 F) ∈ v.asIdeal)
    (hj : jacobiSym (-(d : ℤ)) g = 1) : ∃ r : v.adicCompletion F, r ^ 2 = -(d : v.adicCompletion F) := by
  haveI : Fact g.Prime := ⟨hg⟩
  have hne : (d : ZMod g) ≠ 0 := by
    intro h0
    have h1 : (((-(d : ℤ)) : ℤ) : ZMod g) = 0 := by push_cast; rw [h0, neg_zero]
    have h2 := (legendreSym.eq_zero_iff g (-(d : ℤ))).mpr h1
    first
    | (rw [jacobiSym.legendreSym.to_jacobiSym, hj] at h2; exact one_ne_zero h2)
    | (rw [← jacobiSym.legendreSym.to_jacobiSym] at hj; rw [hj] at h2; exact one_ne_zero h2)
    | (simp only [jacobiSym.legendreSym.to_jacobiSym, hj] at h2; exact one_ne_zero h2)
  have hsqr : IsSquare (((-(d : ℤ)) : ℤ) : ZMod g) := by
    first
    | exact ZMod.isSquare_of_jacobiSym_eq_one hj
    | exact (legendreSym.eq_one_iff g (by push_cast; exact neg_ne_zero.mpr hne)).1
        (by rw [jacobiSym.legendreSym.to_jacobiSym]; exact hj)
  obtain ⟨c, hc⟩ := hsqr
  push_cast at hc
  obtain ⟨a0, ha0⟩ := ZMod.intCast_surjective c
  have hdvd : (g : ℤ) ∣ a0 ^ 2 + d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha0]
    linear_combination -hc
  have h2ne : (2 : ZMod g) ≠ 0 := by
    first
    | exact Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hg2)
    | (intro h
       have h' : ((2 : ℕ) : ZMod g) = 0 := by exact_mod_cast h
       rw [ZMod.natCast_zmod_eq_zero_iff_dvd] at h'
       exact hg2 ((Nat.prime_dvd_prime_iff_eq hg Nat.prime_two).1 h'))
  have hnd : ¬ (g : ℤ) ∣ 2 * a0 := by
    intro h
    have h2 : (((2 * a0 : ℤ)) : ZMod g) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
    push_cast at h2
    rw [ha0] at h2
    have hc0 : c = 0 := (mul_eq_zero.mp h2).resolve_left h2ne
    apply hne
    rw [hc0, mul_zero] at hc
    exact neg_eq_zero.mp hc
  set P : Polynomial ℤ_[g] := Polynomial.X ^ 2 + Polynomial.C (d : ℤ_[g]) with hP
  have hev : P.eval (a0 : ℤ_[g]) = ((a0 ^ 2 + d : ℤ) : ℤ_[g]) := by
    first
    | (simp [hP]; done)
    | (simp [hP]; norm_num; done)
    | (simp [hP]; ring)
  have hder : P.derivative.eval (a0 : ℤ_[g]) = ((2 * a0 : ℤ) : ℤ_[g]) := by
    first
    | (simp [hP]; done)
    | (simp [hP]; norm_num; done)
    | (simp [hP]; ring)
  have hn1 : ‖((a0 ^ 2 + d : ℤ) : ℤ_[g])‖ < 1 := by
    first
    | exact (PadicInt.norm_int_lt_one_iff_dvd _).2 hdvd
    | (rw [PadicInt.norm_lt_one_iff_dvd]; simpa using map_dvd (Int.castRingHom ℤ_[g]) hdvd)
  have hn2 : ‖((2 * a0 : ℤ) : ℤ_[g])‖ = 1 := by
    have hle := PadicInt.norm_le_one ((2 * a0 : ℤ) : ℤ_[g])
    have hnlt : ¬ ‖((2 * a0 : ℤ) : ℤ_[g])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]
      exact hnd
    exact le_antisymm hle (not_lt.mp hnlt)
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := P) (a := (a0 : ℤ_[g])) (by simp only [Polynomial.coe_aeval_eq_eval]; rw [hev, hder, hn2]; simpa using hn1)
  have hz' : z ^ 2 + (d : ℤ_[g]) = 0 := by simpa [hP] using hz
  have hs : z ^ 2 = -(d : ℤ_[g]) := by linear_combination hz'
  have hq : ((z : ℚ_[g])) ^ 2 = -(d : ℚ_[g]) := by
    have := congrArg (fun t : ℤ_[g] => (t : ℚ_[g])) hs
    simpa using this
  refine ⟨LocF.emb v g hgv (z : ℚ_[g]), ?_⟩
  rw [← map_pow, hq, map_neg, map_natCast]
end Formalism.BasicNotions.Examples₂
