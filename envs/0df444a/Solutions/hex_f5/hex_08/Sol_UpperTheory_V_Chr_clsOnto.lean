-- Prove2me | solution 1 for UpperTheory.V.Chr.clsOnto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:57:08.964805+00:00
-- url     : https://prove2.me/submissions/afc8f7ce-4850-4d0d-87a8-89e7bad3cce7

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_1c.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_LengthH0GlobalEqLevelGroup
import Definitions.hex_ee.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbFam
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_33.hex_5f.Thm_UpperTheory_V_Base_galEmbFam
import Theorems.hex_39.hex_b6.Thm_UpperTheory_V_Base_places
import Theorems.hex_f2.hex_6a.Thm_UpperTheory_V_Chr_cls_spec
import Theorems.hex_b4.hex_4d.Thm_UpperTheory_V_LDataCardLeFinrank_princ_le_ineImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr
private theorem cls_eq_of {k Ω : Type} [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    {N : ℕ} [NeZero N] {ζ : Ω} (hζ : IsPrimitiveRoot ζ N) (σ : G k Ω) (u : (ZMod N)ˣ)
    (h : σ ζ = ζ ^ (u : ZMod N).val) : cls k Ω N σ = u := by
  have h1 := cls_spec N σ ζ hζ.pow_eq_one
  rw [h1] at h
  apply Units.ext
  exact ZMod.val_injective N (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)
private theorem aux (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (N : ℕ) [NeZero N]
    (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K] :
    Function.Surjective (cls ℚ Ω N) ∧
      ∀ (l : ℕ) [Fact l.Prime] (A : ValuationSubring Ω), A.valuation (l : Ω) < 1 →
        KStar.TotallyRealRoots.princ l (N.factorization l) ≤ (Ine (F := ℚ) A ⊓ (cls ℚ Ω N).ker).map (cycZ ℚ Ω l) := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : Algebra.IsAlgebraic ℚ Ω := IsAlgClosure.isAlgebraic
  haveI : Normal ℚ Ω := IsAlgClosure.normal ℚ Ω
  let ι : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  letI : Algebra K Ω := ι.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  haveI : IsAlgClosure K Ω := IsAlgClosure.mk ‹_› ‹_›
  have hζK := IsCyclotomicExtension.zeta_spec N ℚ K
  set ζ := IsCyclotomicExtension.zeta N ℚ K
  have hζ : IsPrimitiveRoot (algebraMap K Ω ζ) N :=
    hζK.map_of_injective (algebraMap K Ω).injective
  have hker : ∀ τ : G K Ω, cls ℚ Ω N (galEmb ℚ K Ω τ) = 1 := by
    intro τ
    apply cls_eq_of hζ
    have hτ : galEmb ℚ K Ω τ (algebraMap K Ω ζ) = algebraMap K Ω ζ := τ.commutes ζ
    rw [hτ, Units.val_one, ZMod.val_one_eq_one_mod]
    conv_lhs => rw [← pow_one (algebraMap K Ω ζ), ← Nat.mod_add_div 1 N, pow_add, pow_mul,
      hζ.pow_eq_one, one_pow, mul_one]
  refine ⟨?_, ?_⟩
  · intro u
    let χ : K ≃ₐ[ℚ] K := (IsCyclotomicExtension.Rat.galEquivZMod N K).symm u
    refine ⟨χ.liftNormal Ω, cls_eq_of hζ _ u ?_⟩
    rw [AlgEquiv.liftNormal_commutes,
      IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq N K χ hζK.pow_eq_one]
    have hχ : IsCyclotomicExtension.Rat.galEquivZMod N K χ = u := MulEquiv.apply_symm_apply _ u
    rw [hχ, map_pow]
  · intro l _ A hA
    have hA' : A ≠ ⊤ := by
      intro h
      exact ((places K Ω l A).2.1 h).2 hA
    obtain ⟨v, hv⟩ := (places K Ω l A).1 hA'
    have hvl := ((places K Ω l A).2.2.1 v hv).mp hA
    have h1 := UpperTheory.V.LDataCardLeFinrank.princ_le_ineImage (F := K) (Ω := Ω) (N := N) (K := K)
      (AlgHom.id ℚ K) hvl hv
    refine h1.trans ?_
    unfold UpperTheory.V.LDataCardLeFinrank.ineImage
    have hfam := UpperTheory.V.Base.galEmbFam ℚ K Ω l
    rw [← hfam.2.2.1, ← Subgroup.map_map]
    apply Subgroup.map_mono
    rintro σ ⟨τ, hτ, rfl⟩
    refine ⟨?_, hker τ⟩
    have hI := (hfam.1 A).2
    rw [← hI] at hτ
    exact hτ
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr
namespace UpperTheory.V.Chr
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (N : ℕ) [NeZero N], Function.Surjective (cls ℚ Ω N) ∧
          ∀ (l : ℕ) [Fact l.Prime] (A : ValuationSubring Ω), A.valuation (l : Ω) < 1 →
            KStar.TotallyRealRoots.princ l (N.factorization l) ≤ (Ine (F := ℚ) A ⊓ (cls ℚ Ω N).ker).map (cycZ ℚ Ω l) := by
  intro Ω _ _ _ N _
  exact aux Ω N (CyclotomicField N ℚ)
end UpperTheory.V.Chr
