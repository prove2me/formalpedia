-- Prove2me | solution 1 for GlobalTheory.Mass.Genus.exists_globLat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:45:41.559791+00:00
-- url     : https://prove2.me/submissions/83368c7e-6442-4647-9011-58b1c1f39fba

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Definitions.hex_ab.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EpsMemLatSIff
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryMassLatticeEqGenusMass
import Theorems.hex_42.hex_d2.Thm_GlobalTheory_Mass_Genus_exists_den
import Theorems.hex_38.hex_77.Thm_GlobalTheory_Mass_Genus_mem_gmap
import Theorems.hex_91.hex_91.Thm_GlobalTheory_Mass_Genus_exists_place
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_Mass_Genus_exists_over
import Theorems.hex_e3.hex_4a.Thm_GlobalTheory_Mass_Genus_eps_glob
import Theorems.hex_e7.hex_2b.Thm_GlobalTheory_Mass_Genus_exists_glue
import Theorems.hex_e3.hex_85.Thm_GlobalTheory_Mass_Genus_eps_congr
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d3.hex_af.Thm_Formalism_HermitianLatticesTheory_locBasic
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_22.hex_ec.Thm_Formalism_UG_Final_HermBridgeSurj
import Theorems.hex_a7.hex_ec.Thm_Formalism_UG_P_csEquiv_bc_mulVec
import Theorems.hex_1c.hex_c8.Thm_Formalism_UG_P_global_lattice_isLattice_holds
import Theorems.hex_f1.hex_44.Thm_Formalism_UG_P_rational_points_le_holds
import Theorems.hex_50.hex_b3.Thm_Formalism_UG_P_unitary_isometry_lattice_holds
import Theorems.hex_01.hex_03.Thm_GlobalTheory_InfAdeleCM_exists_over
import Theorems.hex_4a.hex_9d.Thm_GlobalTheory_LocDict_exists_den
import Theorems.hex_25.hex_ec.Thm_GlobalTheory_LocDict_mem_loc_iff
import Theorems.hex_f3.hex_fb.Thm_GlobalTheory_NormSum_RepAt_exists_place
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.UG.CS
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Genus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
local notation "𝓛" => latS (F := F) (FiniteAdeleRing (𝓞 F) F) 𝒮
variable {σ : E →ₐ[F] E} (hs : ∀ e, (σ : E →+* E) ((σ : E →+* E) e) = e) {J : Matrix (Fin n) (Fin n) E}
  {Λ : Submodule (𝓞 E) (Fin n → E)}
namespace GlobalTheory.Mass.Genus
theorem _root_.solution (hfix : ∀ e : E, σ e = e → ∃ a : F, algebraMap F E a = e)
    (hΛ : Module.Finite (𝓞 E) Λ) (hsp : Submodule.span E (Λ : Set (Fin n → E)) = ⊤)
    (N : Submodule (𝓞 E) (Fin n → E))
    (hN : letI := starOfInv (σ : E →+* E) hs; N ∈ Formalism.HermitianLatticesTheory.genus (formJ (σ : E →+* E) hs J 1) Λ) :
    ∃ g ∈ UPts σ J 𝔸, globLat g Λ = N := by
  letI := starOfInv (σ : E →+* E) hs
  obtain ⟨hL, hG⟩ := hN
  have hNf : Module.Finite (𝓞 E) N := Module.Finite.iff_fg.2 hL.fg
  have h1 : ∀ v : HeightOneSpectrum (𝓞 F), ∃ γ ∈ UJ (σ : E →+* E) J, ∀ x : Fin n → E,
      afsplitEps E v • (((bc ιA γ)⁻¹).1 *ᵥ fun i => ιA (x i)) ∈ 𝓛 Λ ↔
        (afsplitEps E v • fun i => ιA (x i)) ∈ 𝓛 N := by
    intro v
    obtain ⟨p, hp, hv⟩ := exists_over (E := E) v
    obtain ⟨u, hu, e⟩ := hG p hp
    obtain ⟨γ, rfl⟩ := Formalism.UG.Final.HermBridgeSurj E (Fin n) _ u hu
    refine ⟨γ, (unitary_isometry_lattice_holds E _ hs (Fin n) J 1 one_ne_zero (map_one _) _).2 hu, fun x => ?_⟩
    rw [← map_inv, csEquiv_bc_mulVec, ← GlobalTheory.LocDict.mem_loc_iff F E σ hs hfix n Λ hΛ hsp v p hp.isPrime hv,
      ← GlobalTheory.LocDict.mem_loc_iff F E σ hs hfix n N hNf hL.span_eq_top v p hp.isPrime hv, ← e, mem_gmap]
  choose γ hγ hγ' using h1
  obtain ⟨a, ha, haN⟩ := exists_den Λ N (Module.Finite.iff_fg.1 hΛ) hL.span_eq_top
  obtain ⟨b, hb, hbΛ⟩ := exists_den N Λ hL.fg hsp
  have hfin : {v : HeightOneSpectrum (𝓞 F) | ((a * b : ℤ) : 𝓞 F) ∈ v.asIdeal}.Finite := by
    have hne : Ideal.span {((a * b : ℤ) : 𝓞 F)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact Int.cast_ne_zero.2 (mul_ne_zero ha hb)
    exact (Ideal.finite_factors hne).subset fun v hv => Ideal.dvd_span_singleton.2 hv
  obtain ⟨g, hg, g1, g2⟩ := exists_glue σ J (fun v => bc ιA (γ v))
    (fun v => rational_points_le_holds F E (Fin n) σ J 𝔸 ⟨γ v, hγ v, rfl⟩) hfin.toFinset
  have hL' := global_lattice_isLattice_holds F E (Fin n) Λ hΛ hsp g
  have key : ∀ p : Ideal (𝓞 E), p.IsMaximal →
      Formalism.HermitianLatticesTheory.loc (K := E) p (globLat g Λ) = Formalism.HermitianLatticesTheory.loc (K := E) p N := by
    intro p hp
    obtain ⟨v, hv⟩ := exists_place (F := F) p hp
    ext x
    rw [GlobalTheory.LocDict.mem_loc_iff F E σ hs hfix n _ (Module.Finite.iff_fg.2 hL'.fg) hL'.span_eq_top v p hp.isPrime hv,
      eps_glob hΛ hsp]
    by_cases h : v ∈ hfin.toFinset
    · rw [eps_congr v (g1 v h), hγ', GlobalTheory.LocDict.mem_loc_iff F E σ hs hfix n N hNf hL.span_eq_top v p hp.isPrime hv]
    · rw [eps_congr v (g2 v h), inv_one, Units.val_one, Matrix.one_mulVec,
        ← GlobalTheory.LocDict.mem_loc_iff F E σ hs hfix n Λ hΛ hsp v p hp.isPrime hv]
      have hm : ((a * b : ℤ) : 𝓞 E) ∉ p := fun h' => h (hfin.mem_toFinset.2 (by
        change _ ∈ v.asIdeal
        rw [← hv, Ideal.mem_comap, map_intCast]; exact h'))
      have hc : ((a * b : ℤ) : 𝓞 E) ∈ Formalism.HermitianLatticesTheory.hcompl (K := E) p := by
        refine Submonoid.subset_closure ⟨hm, fun t ht => ?_⟩
        have : t = ((a * b : ℤ) : 𝓞 E) := RingOfIntegers.coe_injective (by
          rw [ht, map_intCast]; exact map_intCast (σ : E →+* E) _)
        rwa [this]
      constructor
      · rintro ⟨s, hs', hx⟩
        refine ⟨_, mul_mem hc hs', ?_⟩
        rw [mul_smul, Int.cast_smul_eq_zsmul, mul_comm, mul_smul]
        exact zsmul_mem (haN _ hx) _
      · rintro ⟨s, hs', hx⟩
        refine ⟨_, mul_mem hc hs', ?_⟩
        rw [mul_smul, Int.cast_smul_eq_zsmul, mul_smul]
        exact zsmul_mem (hbΛ _ hx) _
  have lg := (Formalism.HermitianLatticesTheory.locBasic (𝓞 E) E (Fin n → E) RingOfIntegers.coe_injective).2.2.1
  exact ⟨g, hg, le_antisymm (lg _ _ fun p hp => (key p hp).le) (lg _ _ fun p hp => (key p hp).ge)⟩
end GlobalTheory.Mass.Genus
