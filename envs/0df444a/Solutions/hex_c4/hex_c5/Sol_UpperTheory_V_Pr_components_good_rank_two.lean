-- Prove2me | solution 1 for UpperTheory.V.Pr.components_good_rank_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:34:19.824155+00:00
-- url     : https://prove2.me/submissions/aecf91cf-1b58-441b-b622-14a59195c84f

import Definitions.hex_85.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PropagationTheoremGL2
import Definitions.hex_e0.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ExistsNicePrimeAboveOfLargeDim
import Definitions.hex_2b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_LocProp
import Definitions.hex_4f.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_GlobProp
import Definitions.hex_47.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ChartOfFlat
import Definitions.hex_99.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_GlobOfCharts
import Definitions.hex_0f.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_IsInternalCongr
import Definitions.hex_48.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_MinHom
import Definitions.hex_0f.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_MonMemPow
import Definitions.hex_26.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FibreClosed
import Definitions.hex_d2.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ResEqOf
import Definitions.hex_d7.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocFlat
import Definitions.hex_65.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocRho
import Definitions.hex_de.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PreconnectedRankTwo
import Definitions.hex_18.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ChainedBot
import Definitions.hex_4f.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Seedpt
import Definitions.hex_70.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ComponentsGoodRankTwo
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_d4.hex_b3.Thm_UpperTheory_V_Fr_Frame_Low_map
import Theorems.hex_e9.hex_b6.Thm_UpperTheory_V_Fr_gr_A
import Theorems.hex_96.hex_7b.Thm_UpperTheory_V_Fr_jac
import Theorems.hex_84.hex_30.Thm_UpperTheory_V_Fr_l41
import Theorems.hex_89.hex_f2.Thm_UpperTheory_V_Fr_loc_ex
import Theorems.hex_9a.hex_6b.Thm_UpperTheory_V_Fr_loc_flat
import Theorems.hex_58.hex_de.Thm_UpperTheory_V_Fr_loc_rho
import Theorems.hex_88.hex_12.Thm_UpperTheory_V_Fr_min_hom
import Theorems.hex_be.hex_59.Thm_UpperTheory_V_Fr_preconnected_rank_two
import Theorems.hex_3a.hex_2d.Thm_UpperTheory_V_Fr_seedpt
import Theorems.hex_4e.hex_3d.Thm_UpperTheory_V_Fr_sharp2
import Theorems.hex_90.hex_61.Thm_UpperTheory_V_Pr_chartOfFlat
import Theorems.hex_d1.hex_97.Thm_UpperTheory_V_Pr_exists_nice_prime_above_of_large_dim
import Theorems.hex_eb.hex_31.Thm_UpperTheory_V_Pr_globOfCharts
import Theorems.hex_ec.hex_c5.Thm_UpperTheory_V_Pr_globProp
import Theorems.hex_69.hex_9e.Thm_UpperTheory_V_Pr_locProp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.Fr UpperTheory.V.Pr
set_option linter.overlappingInstances false
noncomputable section
private theorem comp_min {A : Type} [CommRing A] {Y : Set (PrimeSpectrum A)}
    (hY : Y ∈ irreducibleComponents (PrimeSpectrum A)) : ∃ η ∈ minimalPrimes A, ∀ p, p ∈ Y ↔ η ≤ p.asIdeal := by
  rw [← PrimeSpectrum.zeroLocus_minimalPrimes] at hY
  obtain ⟨η, hη, rfl⟩ := hY
  exact ⟨η, hη, fun _ => Iff.rfl⟩
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O]
  {F : Frame l (ResidueField O)} {C₀ : ℕ}
private theorem ti_down {R : Type} [CommRing R] (ρ : NRep F 2 R) {P Q : Ideal R} (h : P ≤ Q) (hQ : ρ.TI Q) :
    ρ.TI P :=
  ⟨⟨fun a => hQ.1.1 (a.trans h), fun a => hQ.1.2 (a.trans h)⟩, fun a => absurd a (by decide)⟩
private theorem ld_ok (hF : F.Ok C₀) (hB : F.Big C₀) {S : Space O F 2} {M : Ideal S.B} (hM : S.FinLam M)
    (h1 : P1' S M) {x : Ideal S.A} (hx : ¬ S.u.triP ≤ x) (L : S.Loc x) : (ld M L).Ok := by
  obtain ⟨hc, ht⟩ := sharp2 hF S x L hB hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q h hP
    exact le_trans hP (Ideal.comap_mono (Ideal.comap_mono h))
  · intro P Q h hQ
    exact ti_down _ h hQ
  · intro p hp
    exact Or.inl ⟨hp.off, fun a => absurd a (by decide)⟩
  · intro I hI hd
    obtain ⟨p, hp, hle⟩ := exists_nice_prime_above_of_large_dim l O F C₀ 2 hF hB (Or.inl rfl) S x L hx M hM I.asIdeal hI hd
    exact ⟨⟨p, hp.prime⟩, hp, hle⟩
  · intro e he
    exact absurd he (Set.notMem_empty _)
  · intro P _ hP
    exact hP
  · intro P Q hP hQ
    have key : ∀ q : Ideal L.R, Relation.ReflTransGen
        (fun P Q => P ∈ (⊥ : Ideal L.R).minimalPrimes ∧ Q ∈ (⊥ : Ideal L.R).minimalPrimes ∧
          ((2 * F.d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (L.R ⧸ (P ⊔ Q))) P.asIdeal q →
        ∀ Q : PrimeSpectrum L.R, Q.asIdeal = q → Relation.ReflTransGen (ld M L).Adj P Q := by
      intro q h
      induction h with
      | refl =>
        intro Q hQ
        rw [PrimeSpectrum.ext hQ]
      | @tail b c _ hbc ih =>
        intro Q hQ
        subst hQ
        exact (ih ⟨b, hbc.1.1.1⟩ rfl).tail hbc
    exact key _ (hc.2 _ hP _ hQ) Q rfl
  · intro P hP
    exact Or.inl (ht _ hP)
  · intro p hp hI hG P hP
    exact h1 x L p.asIdeal hp hI hG P.asIdeal P.2 hP
  · intro p _ he
    exact absurd he (Set.notMem_empty _)
private theorem ti_open (S : Space O F 2) (M : Ideal S.B) : IsOpen (gd S M).TI := by
  have : (gd S M).TI = (PrimeSpectrum.zeroLocus (S.u.triP : Set S.A))ᶜ ∩
      (PrimeSpectrum.zeroLocus (S.u.triM : Set S.A))ᶜ := by
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, fun a => absurd a (by decide)⟩⟩
  rw [this]
  exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl.inter (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
private theorem good_closed (S : Space O F 2) (M : Ideal S.B) : IsClosed (gd S M).Good := by
  have : (gd S M).Good = PrimeSpectrum.zeroLocus (M.map (S.inc : S.B →+* S.A) : Set S.A) := by
    ext p
    exact Ideal.map_le_iff_le_comap.symm
  rw [this]
  exact PrimeSpectrum.isClosed_zeroLocus _
private theorem at_pt (hF : F.Ok C₀) (hB : F.Big C₀) {S : Space O F 2} {M : Ideal S.B} (hM : S.FinLam M)
    (h1 : P1' S M) {x : PrimeSpectrum S.A} (hx : ¬ S.u.triP ≤ x.asIdeal) (L : S.Loc x.asIdeal) :
    (∀ Y Y', (gd S M).CompI Y → (gd S M).CompI Y' → x ∈ Y → x ∈ Y' → Y ⊆ (gd S M).Good → Y' ⊆ (gd S M).Good) ∧
      (∃ Y, (gd S M).CompI Y ∧ x ∈ Y) ∧
      ((∃ I ∈ (ld M L).Good, I ∈ (ld M L).TI ∧ ((ld M L).D1 : WithBot ℕ∞) ≤ qdim I.asIdeal) →
        ∃ Y, (gd S M).CompI Y ∧ Y ⊆ (gd S M).Good) := by
  obtain ⟨hc, ht⟩ := sharp2 hF S x.asIdeal L hB hx
  letI : Algebra S.A L.R := (L.ι : S.A →+* L.R).toAlgebra
  haveI : Module.Flat S.A L.R := (loc_flat hF (Or.inl rfl) S x.asIdeal L).1
  have ch := chartOfFlat (PrimeSpectrum S.A) S.A id Topology.IsOpenEmbedding.id L.R
  have hpt : id (PrimeSpectrum.comap (algebraMap S.A L.R) (closedPoint L.R)) = x := PrimeSpectrum.ext L.lies
  rw [hpt] at ch
  have hr := (loc_rho hF (Or.inl rfl) S x.asIdeal L).2.2.1
  obtain ⟨a, b, c⟩ := globOfCharts _ (gd S M) (ti_open S M) (good_closed S M) x L.R _ ch (ld M L) (by
    ext p
    exact and_congr (and_congr (hr p.asIdeal).1.not (hr p.asIdeal).2.1.not)
      (imp_congr Iff.rfl (hr p.asIdeal).2.2.not)) rfl (locProp _ _ (ld_ok hF hB hM h1 hx L))
  refine ⟨a fun P hP => le_trans ?_ (hc.1 P hP), b fun P hP => ht _ hP, c⟩
  exact Nat.cast_le.2 (Nat.le_succ _)
end
end

set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.Fr UpperTheory.V.Pr
set_option linter.overlappingInstances false
namespace UpperTheory.V.Pr
theorem _root_.solution :
    UpperTheory.V.Pr.PropagationTheoremGL2 := by
  intro l _ O _ _ _ _ F C₀ hF hB S M hM h1 hS
  haveI : IsNoetherianRing S.A := (gr_A hF (Or.inl rfl) S).2.2.2.2.2.1
  have hok : (gd S M).Ok := by
    refine ⟨fun p hp => hp.1, preconnected_rank_two hF S, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro C hC ⟨p, hp, hp'⟩
      obtain ⟨x, ⟨⟨a, -⟩, b⟩, c⟩ := jac hF (Or.inl rfl) S C hC Set.univ isOpen_univ ⟨p, ⟨hp, trivial⟩, hp'⟩
      exact ⟨x, a, b, c⟩
    · intro p hp
      rw [mem_closure_iff]
      intro U hU hpU
      obtain ⟨x, ⟨⟨-, a⟩, b⟩, c⟩ := jac hF (Or.inl rfl) S Set.univ isClosed_univ U hU ⟨p, ⟨trivial, hpU⟩, hp⟩
      exact ⟨x, a, ⟨b, c⟩, Set.notMem_empty _⟩
    · rintro Y ⟨hY, p, hp, hpI⟩
      obtain ⟨η, hη, hi⟩ := comp_min hY
      obtain ⟨x, -, b, c⟩ := l41 hF (Or.inl rfl) S η hη.1.1 (min_hom hF (Or.inl rfl) S η hη)
        fun h => hpI.1.1 (h.trans ((hi p).1 hp))
      exact ⟨x, (hi x).2 c, b⟩
    · intro x hx
      obtain ⟨L⟩ := loc_ex hF (Or.inl rfl) S x.asIdeal hx.2 hx.1.1
      exact (at_pt hF hB hM h1 hx.1.2 L).1
    · rintro x ⟨hx, -⟩
      obtain ⟨L⟩ := loc_ex hF (Or.inl rfl) S x.asIdeal hx.2 hx.1.1
      exact (at_pt hF hB hM h1 hx.1.2 L).2.1
    · obtain ⟨ξ, Z, hξ, hI, hZ, hMZ, hZξ, hd⟩ := hS
      obtain ⟨x, hm, hx, H⟩ := seedpt hF (Or.inl rfl) S Z ξ hZ hξ hI hZξ
      obtain ⟨L⟩ := loc_ex hF (Or.inl rfl) S x.asIdeal hm hx.1
      obtain ⟨P, hP, hPI, hπ, hdim⟩ := H L
      refine (at_pt hF hB hM h1 hx.2 L).2.2 ⟨⟨P, hP⟩, hMZ.trans hπ.ge, hPI, ?_⟩
      show ((2 * F.d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (L.R ⧸ P)
      rw [hdim, show ringKrullDim (S.B ⧸ Z) = _ from hd]
      exact_mod_cast (by omega : 2 * F.d + 1 ≤ 1 + 2 * F.d + 1)
  intro p hp hI
  exact globProp _ (gd S M) hok (a := ⟨p, hp⟩) hI
end UpperTheory.V.Pr
