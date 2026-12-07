-- Prove2me | solution 1 for UpperTheory.V.Kum.pullOnto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:45.651479+00:00
-- url     : https://prove2.me/submissions/1f7f710d-a9fe-4206-b1d9-9d27a9c73b8f

import Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
import Definitions.hex_ce.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ArtKer
import Definitions.hex_d6.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ArtFrob
import Definitions.hex_b9.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ArtSurj
import Definitions.hex_0a.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullMem
import Definitions.hex_c4.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ToGalDict
import Definitions.hex_86.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PlaceDict
import Definitions.hex_ae.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullOnto
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver
import Theorems.hex_74.hex_3a.Thm_UpperTheory_V_Base_galEmbTop
import Theorems.hex_47.hex_2c.Thm_UpperTheory_V_Kum_artFrob
import Theorems.hex_63.hex_49.Thm_UpperTheory_V_Kum_artKer
import Theorems.hex_d8.hex_d9.Thm_UpperTheory_V_Kum_artSurj
import Theorems.hex_26.hex_2e.Thm_UpperTheory_V_Kum_clPull_apply
import Theorems.hex_87.hex_bb.Thm_UpperTheory_V_Kum_placeDict
import Theorems.hex_43.hex_85.Thm_UpperTheory_V_Kum_pullMem
import Theorems.hex_cc.hex_fc.Thm_UpperTheory_V_Kum_toGalDict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
namespace UpperTheory.V.Kum
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K Ω] [IsScalarTower F K Ω] [IsAlgClosure K Ω] (U : Subgroup (G F Ω)) (hU : U ≤ galOf F K Ω) (N : ℕ) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M], N ≠ 0 → galOf F K Ω ≤ U → (IsTotallyComplex K ∨ ∀ m : M, 2 • m = 0 → m = 0) → (ClDual K N R M).map (clPull K hU R M) = XDual N U R M := by
  intro F Ω _ _ _ _ _ K _ _ _ _ _ _ U hU N R M _ _ _ hN hU' hK
  refine le_antisymm (pullMem F Ω K U hU N R M hN).1 fun φ hφ => ?_
  obtain ⟨hlc, hadd, hI, hD⟩ := hφ
  obtain ⟨hDec, hIne, -, -⟩ := toGalDict F Ω K U hU
  obtain ⟨hE, -, -⟩ := galEmbTop F K Ω
  let ι : G K Ω →* U := (galEmb F K Ω).codRestrict U fun σ => hU' (galEmb_mem F K Ω σ)
  have hι : Continuous ι := hE.continuous.subtype_mk _
  have h1 : ∀ σ, toGal K hU (ι σ) = σ := fun σ => AlgEquiv.ext fun x => rfl
  have h2 : ∀ u, ι (toGal K hU u) = u := fun u => Subtype.ext (AlgEquiv.ext fun x => rfl)
  let φ' : U →* Multiplicative M := MonoidHom.mk' (fun u => Multiplicative.ofAdd (φ u)) fun a b => by
    rw [hadd, ofAdd_add]
  let χ : G K Ω →* Multiplicative M := φ'.comp ι
  have hχ : ∀ σ, χ σ = 1 ↔ φ (ι σ) = 0 := fun σ => Iff.rfl
  have hker : (artCl K Ω).ker ≤ χ.ker := by
    refine artKer K Ω (Multiplicative M) χ ?_ (fun A σ hσ => ?_) fun c hc => ?_
    · exact (hlc.comp_continuous hι).isOpen_fiber 0
    · exact (hχ σ).2 (hI A _ ((hIne A _).1 ((h1 σ).symm ▸ hσ)))
    · obtain ⟨j, hj⟩ := hc
      rcases hK with hK | hK
      · refine absurd ?_ (InfinitePlace.not_isReal_iff_isComplex.2
          (hK.isComplex (InfinitePlace.mk (j.comp (algebraMap K Ω)))))
        rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
        ext x
        have := hj (algebraMap K Ω x)
        rw [show c.toRingEquiv (algebraMap K Ω x) = algebraMap K Ω x from c.commutes x] at this
        exact this.symm
      · have hcc : c * c = 1 := AlgEquiv.ext fun x => j.injective (by
          have e1 := hj (c x)
          have e2 := hj x
          exact e1.trans ((congrArg _ e2).trans (Complex.conj_conj _)))
        have e : χ c * χ c = 1 := by rw [← map_mul, hcc, map_one]
        refine (hχ c).2 (hK _ ?_)
        rw [two_nsmul]
        exact e
  let θ := MonoidHom.liftOfSurjective (artCl K Ω) (artSurj K Ω).1 ⟨χ, hker⟩
  have hθ : ∀ σ, θ (artCl K Ω σ) = χ σ := fun σ =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨χ, hker⟩ σ
  refine ⟨fun c => Multiplicative.toAdd (θ c), ⟨fun a b => congrArg Multiplicative.toAdd (θ.map_mul a b), fun v hv => ?_⟩, funext fun u => ?_⟩
  · obtain ⟨A, hA⟩ := exists_isPlaceOver Ω v
    obtain ⟨σ, hσ⟩ := exists_isFrob hA
    show Multiplicative.toAdd (θ (primeCl v)) = 0
    rw [← artFrob K Ω A v σ hA hσ, hθ]
    exact hD A (((placeDict K Ω).2.2.2 A v N hA).2 hv) _ ((hDec A _).1 ((h1 σ).symm ▸ hσ.1))
  · rw [clPull_apply, hθ]
    exact congrArg φ (h2 u)
end UpperTheory.V.Kum
