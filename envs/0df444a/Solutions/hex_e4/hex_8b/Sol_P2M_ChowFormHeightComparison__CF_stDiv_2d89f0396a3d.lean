-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_stDiv_2d89f0396a3d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:45:35.124875+00:00
-- url     : https://prove2.me/submissions/5f129217-e5e4-42ac-a92f-ebb2455cfd06

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Theorems.hex_9c.hex_7b.Thm_P2M_ChowFormHeightComparison__CF_P_len_equiv_67f6fa665c71
import Theorems.hex_5a.hex_28.Thm_P2M_ChowFormHeightComparison__CF_P_exists_ch_47c0d4289d50
import Theorems.hex_5b.hex_14.Thm_P2M_ChowFormHeightComparison__CF_P_exists_mem_fca16b19dbbd
import Theorems.hex_63.hex_c2.Thm_P2M_ChowFormHeightComparison__CF_P_isUnit_germ_8f3e6b33c28c
import Theorems.hex_e8.hex_3b.Thm_P2M_ChowFormHeightComparison__CF_P_Ch_one_69b45adf29f3
import Theorems.hex_9d.hex_8d.Thm_P2M_ChowFormHeightComparison__CF_P_Ch_ptIdeal_eq_92d561661b6c
import Theorems.hex_0d.hex_91.Thm_P2M_ChowFormHeightComparison__CF_P_Ch_germ_comb_ac4e531d9998
import Theorems.hex_c1.hex_f6.Thm_P2M_ChowFormHeightComparison__CF_P_mem_iff_5ed921903b85
import Theorems.hex_5d.hex_f9.Thm_P2M_ChowFormHeightComparison__CF_P_qOf_generic_ce7f8ca6a9d7
import Theorems.hex_d6.hex_7c.Thm_GlobalTheory_Cartier_mult_divOfSec
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_7f.hex_00.Thm_GlobalTheory_ProjSpace_IsCoordFamily_exists_mem
import Theorems.hex_2e.hex_1a.Thm_P2M_ChowFormHeightComparison__CF_A_X_notMem_pr_942a78590646
import Theorems.hex_05.hex_3e.Thm_P2M_ChowFormHeightComparison__CF_A_localMult_pr_0782b457562e
import Theorems.hex_72.hex_40.Thm_P2M_ChowFormHeightComparison__CF_A_mem_minimalPrimes_iff_f390dcd267a4
import Theorems.hex_3a.hex_71.Thm_P2M_ChowFormHeightComparison__CF_A_mem_pr_homog_b150ce438c0c
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
namespace ChowFormHeightComparison₂.CF.P
open ChowFormHeightComparison₂.CF.A
variable {R : Type} [CommRing R] {Z : Scheme.{0}} {B : LB Z} {m : ℕ} {p : Z ⟶ Sp R} {s : Fin m → B.Sec}
variable {k : Fin m} {t : Fin m → Γ(Z, nonzeroLocus (s k))}
private theorem linForm_isHomogeneous_one_minimal_prime_dimensions (u : Fin m → R) :
    (GroundTheory.Heights₂.Heights.linForm u).IsHomogeneous 1 := by
  unfold GroundTheory.Heights₂.Heights.linForm
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (u j) j
variable [IsIntegral Z]
end ChowFormHeightComparison₂.CF.P
namespace ChowFormHeightComparison₂.CF
private theorem mem_minimalPrimes_span_iff_mem_height_eq_one {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (q : Ideal A) [q.IsPrime] {f : A} (hf : f ≠ 0) :
    q ∈ (Ideal.span {f}).minimalPrimes ↔ f ∈ q ∧ q.height = 1 := by
  have hpos : ∀ (p : Ideal A) [p.IsPrime], f ∈ p → 1 ≤ p.height := by
    intro p _ hfp
    have hlt : (⊥ : Ideal A) < p := by
      refine bot_lt_iff_ne_bot.mpr fun hp => hf ?_
      rw [hp, Ideal.mem_bot] at hfp
      exact hfp
    exact le_trans le_add_self (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  constructor
  · intro hq
    have hfq : f ∈ q := hq.1.2 (Ideal.mem_span_singleton_self f)
    exact ⟨hfq, le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq)
      (hpos q hfq)⟩
  · rintro ⟨hfq, hq1⟩
    refine ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).mpr hfq⟩, ?_⟩
    rintro p ⟨hp, hfp⟩ hpq
    haveI := hp
    by_contra hne
    have hlt : p < q := lt_of_le_not_ge hpq hne
    have h1 := hpos p ((Ideal.span_singleton_le_iff_mem _).mp hfp)
    have h2 := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
    rw [hq1] at h2
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
end ChowFormHeightComparison₂.CF
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
open ChowFormHeightComparison₂.CF.A ChowFormHeightComparison₂.CF.P
namespace ChowFormHeightComparison₂.CF
theorem _root_.solution : StDiv := by
  intro R _ _ Z _ _ p B m s hE u su hsu hu
  have hB := hE.isLB
  have core : ∀ z : Z,
      ((divOfSec hB su hu).mult z ≠ 0 ↔ ptIdeal p s z ∈
        relComps (ptIdeal p s (genericPoint Z) ⊔ Ideal.span {GroundTheory.Heights₂.Heights.linForm u})) ∧
      ((divOfSec hB su hu).mult z ≠ 0 → (divOfSec hB su hu).mult z =
        ↑(localMult (ptIdeal p s (genericPoint Z) ⊔ Ideal.span {GroundTheory.Heights₂.Heights.linForm u})
          (ptIdeal p s z))) := by
    intro z
    obtain ⟨k, hz⟩ := P.exists_mem hE z
    obtain ⟨t, h⟩ := P.exists_ch hE k
    have h1 := h.one hB
    have hη : genericPoint Z ∈ nonzeroLocus (s k) :=
      ((genericPoint_spec Z).mem_open_set_iff (nonzeroLocus (s k)).isOpen).mpr
        ⟨z, Set.mem_univ _, hz⟩
    haveI : Nonempty (nonzeroLocus (s k)) := ⟨⟨z, hz⟩⟩
    haveI : IsNoetherianRing Γ(Z, nonzeroLocus (s k)) :=
      IsLocallyNoetherian.component_noetherian ⟨_, h.aff⟩
    have hf0 : eval₂Hom (algX p (nonzeroLocus (s k))) t (GroundTheory.Heights₂.Heights.linForm u) ≠ 0 := by
      have hnm := (P.mem_iff hE hsu (genericPoint Z)).mp hu
      rw [h.ptIdeal_eq hB hη, qOf_generic, ChowFormHeightComparison₂.CF.A.mem_pr_homog (linForm_isHomogeneous_one_minimal_prime_dimensions u)] at hnm
      intro h0
      exact hnm (by rw [Ideal.mem_bot]; exact h0)
    rw [h.ptIdeal_eq hB hz, h.ptIdeal_eq hB hη, qOf_generic]
    have hrel : pr (algX p (nonzeroLocus (s k))) t (qOf h.aff hz) ∈
        relComps (pr (algX p (nonzeroLocus (s k))) t ⊥ ⊔ Ideal.span {GroundTheory.Heights₂.Heights.linForm u}) ↔
        qOf h.aff hz ∈ (Ideal.span {eval₂Hom (algX p (nonzeroLocus (s k))) t
          (GroundTheory.Heights₂.Heights.linForm u)}).minimalPrimes := by
      rw [← ChowFormHeightComparison₂.CF.A.mem_minimalPrimes_iff h.surj h1 u (qOf h.aff hz)]
      exact ⟨fun H => H.1, fun H => ⟨H, k, ChowFormHeightComparison₂.CF.A.X_notMem_pr h1 _⟩⟩
    rw [hrel, ChowFormHeightComparison₂.CF.A.localMult_pr h.surj h1 u (qOf h.aff hz)]
    have hzc : z ∈ (⨆ i, B.U i) := by
      rw [hB.cover]
      trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hzc
    letI : Algebra Γ(Z, nonzeroLocus (s k)) (Z.presheaf.stalk z) :=
      (Z.presheaf.germ _ z hz).hom.toAlgebra
    haveI : IsLocalization.AtPrime (Z.presheaf.stalk z) (qOf h.aff hz) :=
      h.aff.isLocalization_stalk ⟨z, hz⟩
    have hht : Order.coheight z = (qOf h.aff hz).height := by
      have e1 := ringKrullDim_stalk_eq_coheight z
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height (qOf h.aff hz) (Z.presheaf.stalk z)] at e1
      exact (WithBot.coe_inj.mp e1).symm
    have hg := h.germ_comb hsu hz hi
    have hunit := (isUnit_germ hi).mp hz
    have hspan : Ideal.span {(Z.presheaf.germ _ z hi).hom (su.f i)} =
        Ideal.span {algebraMap _ (Z.presheaf.stalk z)
          (eval₂Hom (algX p (nonzeroLocus (s k))) t (GroundTheory.Heights₂.Heights.linForm u))} := by
      rw [hg]
      exact Ideal.span_singleton_mul_right_unit hunit _
    have hlen : Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z ⧸ Ideal.span {algebraMap _
          (Z.presheaf.stalk z) (eval₂Hom (algX p (nonzeroLocus (s k))) t
            (GroundTheory.Heights₂.Heights.linForm u))}) =
        Module.length (Localization.AtPrime (qOf h.aff hz))
          (Localization.AtPrime (qOf h.aff hz) ⧸ Ideal.map (algebraMap _ (Localization.AtPrime
            (qOf h.aff hz))) (Ideal.span {eval₂Hom (algX p (nonzeroLocus (s k))) t
              (GroundTheory.Heights₂.Heights.linForm u)})) := by
      have he := (IsLocalization.algEquiv (qOf h.aff hz).primeCompl
        (Localization.AtPrime (qOf h.aff hz)) (Z.presheaf.stalk z)).commutes
          (eval₂Hom (algX p (nonzeroLocus (s k))) t (GroundTheory.Heights₂.Heights.linForm u))
      rw [Ideal.map_span, Set.image_singleton, ← he]
      exact len_equiv (IsLocalization.algEquiv (qOf h.aff hz).primeCompl
        (Localization.AtPrime (qOf h.aff hz)) (Z.presheaf.stalk z)).toRingEquiv _
    have hLM : localMult (Ideal.span {eval₂Hom (algX p (nonzeroLocus (s k))) t
          (GroundTheory.Heights₂.Heights.linForm u)}) (qOf h.aff hz) =
        (Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z ⧸ Ideal.span {algebraMap _
          (Z.presheaf.stalk z) (eval₂Hom (algX p (nonzeroLocus (s k))) t
            (GroundTheory.Heights₂.Heights.linForm u))})).toNat := by
      rw [hlen]
      unfold localMult
      rw [dif_pos (show (qOf h.aff hz).IsPrime from inferInstance)]
    by_cases hc : Order.coheight z = 1
    · have hmult := GlobalTheory.Cartier.mult_divOfSec (hL := hB) (s := su) (hs := hu) hc hi
      rw [hmult, hspan, ← hLM]
      refine ⟨?_, fun _ => rfl⟩
      rw [mem_minimalPrimes_span_iff_mem_height_eq_one _ hf0, ← hht, hc, and_iff_left rfl, hLM]
      haveI : Ring.KrullDimLE 1 (Z.presheaf.stalk z) := krullDimLE_of_coheight_le hc.le
      have hne0 : algebraMap _ (Z.presheaf.stalk z)
          (eval₂Hom (algX p (nonzeroLocus (s k))) t (GroundTheory.Heights₂.Heights.linForm u)) ≠ 0 := by
        intro h0
        apply hf0
        exact germ_injective_of_isIntegral Z z hz (h0.trans (map_zero _).symm)
      have hfin := isFiniteLength_quotient_span_singleton (Z.presheaf.stalk z)
        (mem_nonZeroDivisors_of_ne_zero hne0)
      have hntop := Module.length_ne_top_iff.mpr hfin
      rw [Nat.cast_ne_zero, Ne, ENat.toNat_eq_zero, or_iff_left hntop, Module.length_eq_zero_iff,
        Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top,
        IsLocalization.AtPrime.isUnit_to_map_iff (Z.presheaf.stalk z) (qOf h.aff hz)]
      exact not_not
    · have h0 : (divOfSec hB su hu).mult z = 0 := by
        by_contra hne
        exact hc (GlobalTheory.Cartier.CartierDiv.coheight_eq_one_of_mult_ne_zero hne)
      rw [h0]
      refine ⟨⟨fun H => absurd rfl H, fun H => absurd ?_ hc⟩, fun H => absurd rfl H⟩
      rw [hht]
      exact ((mem_minimalPrimes_span_iff_mem_height_eq_one _ hf0).mp H).2
  exact ⟨fun z => (core z).1, fun z => (core z).2⟩
end ChowFormHeightComparison₂.CF
