-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.exists_localChar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:01:59.604637+00:00
-- url     : https://prove2.me/submissions/6b53268f-e361-438d-b085-43c5ca7a4939

import Mathlib
import Definitions.hex_1a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOneStatement
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupAtPlaceDenseInDecompositionGroupStatement
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_02.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CyclicCMExtension
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
import Theorems.hex_93.hex_8b.Thm_GlobalTheory_T_weilGroupAtPlace_dense_in_decompositionGroup
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec
import Theorems.hex_0a.hex_12.Thm_GlobalTheory_WeilDeligne_mem_Weil
import Theorems.hex_e7.hex_6a.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_dvd_of_pow_sub_one_dvd
import Theorems.hex_f9.hex_78.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_eq_one_of_val_sub_one_lt
import Theorems.hex_90.hex_43.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_exists_fd_fix_le
import Theorems.hex_f3.hex_91.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_exists_gen
import Theorems.hex_8a.hex_ac.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_natCast_normV_mem
import Theorems.hex_d0.hex_10.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_Loc_val_eq_one_of_pow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
section Deg
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable [IsAlgClosure E Ω]
theorem dvd_deg_of_fix {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w) {m : ℕ}
    (hm : 0 < m) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (normV w ^ m - 1)) (σ : Weil h) (hσ : (σ : G E Ω) ζ = ζ) :
    (m : ℤ) ∣ deg σ := by
  have hq : 1 < normV w := one_lt_normV w
  set q := normV w with hq_def
  set N := q ^ m - 1 with hN_def
  have hqm : 1 < q ^ m := Nat.one_lt_pow hm.ne' hq
  have hN0 : 0 < N := by omega
  have hqv : A.valuation (q : Ω) < 1 := by
    have := (h ((normV w : ℕ) : 𝓞 E)).2 (natCast_normV_mem w)
    simpa using this
  have hNv : A.valuation (N : Ω) = 1 := by
    rw [hN_def, Nat.cast_sub hqm.le, Nat.cast_pow, Nat.cast_one, Valuation.map_sub_eq_of_lt_right, map_one]
    rw [map_pow, map_one]; exact pow_lt_one₀ zero_le hqv hm.ne'
  have hζN : ζ ^ N = 1 := hζ.pow_eq_one
  have hζv : A.valuation ζ = 1 := val_eq_one_of_pow hN0 hζN
  have hcop : Nat.Coprime N q := by
    have hc : Nat.Coprime N (N + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right N)
    have e : N + 1 = q ^ m := by omega
    rw [e] at hc
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self q hm.ne') hc
  have key : ∀ s t : ℕ, s ≤ t → A.valuation (ζ ^ (q ^ s) - ζ ^ (q ^ t)) < 1 → m ∣ t - s := by
    intro s t hst hv
    have hqst : q ^ s ≤ q ^ t := Nat.pow_le_pow_right (by omega) hst
    have hr : (ζ ^ (q ^ t - q ^ s)) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζN, one_pow]
    have e : ζ ^ (q ^ s) - ζ ^ (q ^ t) = -(ζ ^ (q ^ s) * (ζ ^ (q ^ t - q ^ s) - 1)) := by
      have : ζ ^ (q ^ t) = ζ ^ (q ^ s) * ζ ^ (q ^ t - q ^ s) := by rw [← pow_add, Nat.add_sub_cancel' hqst]
      rw [this]; ring
    have hr1 : A.valuation (ζ ^ (q ^ t - q ^ s) - 1) < 1 := by
      rw [e, Valuation.map_neg, map_mul, map_pow, hζv, one_pow, one_mul] at hv; exact hv
    have hr' := eq_one_of_val_sub_one_lt hNv hr hr1
    have hdvd : N ∣ q ^ t - q ^ s := (hζ.pow_eq_one_iff_dvd _).1 hr'
    have hsplit : q ^ t - q ^ s = q ^ s * (q ^ (t - s) - 1) := by
      rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' hst]
    rw [hsplit] at hdvd
    exact dvd_of_pow_sub_one_dvd hq hm _ ((hcop.pow_right s).dvd_of_dvd_mul_left hdvd)
  obtain ⟨a, b, hab⟩ := (mem_Weil h).1 σ.2
  rw [deg_eq hab]
  have hc := hab.2 ζ (le_of_eq hζv)
  rw [hσ] at hc
  rcases le_total b a with hba | hab'
  · obtain ⟨k, hk⟩ := key b a hba hc
    refine ⟨k, ?_⟩
    have : a = b + m * k := by omega
    rw [this]; push_cast; ring
  · have hc' : A.valuation (ζ ^ (q ^ a) - ζ ^ (q ^ b)) < 1 := by rwa [Valuation.map_sub_swap] at hc
    obtain ⟨k, hk⟩ := key a b hab' hc'
    refine ⟨-k, ?_⟩
    have : b = a + m * k := by omega
    rw [this]; push_cast; ring
end Deg
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
section Main
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
theorem exists_localChar {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w)
    (V : Subgroup (Weil h)) (hVn : V.Normal) (hp : V.index.Prime) (hV : SmoothSub V) :
    ∃ (y : Ω) (χ : Dec (F := E) A →* ℂˣ), (∀ d : Dec (F := E) A, (d : G E Ω) y = y → χ d = 1) ∧
      ∀ σ : Weil h, σ ∈ V ↔ χ ⟨σ, Weil_le_Dec h σ.2⟩ = 1 := by
  classical
  obtain ⟨O, hOo, hOV⟩ := hV
  set p := V.index with hp_def
  have : IsGalois E Ω := inferInstance
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have : Algebra.IsAlgebraic E Ω := IsAlgClosure.isAlgebraic
  obtain ⟨L₀, hL₀, hL₀O⟩ := exists_fd_fix_le O hOo
  let L₁ := IntermediateField.normalClosure E L₀ Ω
  have : FiniteDimensional E L₁ := inferInstance
  have : IsGalois E L₁ := inferInstance
  have hL₀L₁ : L₀ ≤ L₁ := IntermediateField.le_normalClosure L₀
  have hfixO : ∀ g : G E Ω, g ∈ L₁.fixingSubgroup → g ∈ O := fun g hg ↦
    hL₀O (IntermediateField.fixingSubgroup_le hL₀L₁ hg)

  let φ : Weil h := frob h
  set n := orderOf (AlgEquiv.restrictNormalHom L₁ (φ : G E Ω)) with hn_def
  have hnpos : 0 < n := orderOf_pos _
  have hφn : ((φ ^ n : Weil h) : G E Ω) ∈ L₁.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, Subgroup.coe_pow, map_pow,
      pow_orderOf_eq_one]

  have hpp : 0 < p := hp.pos
  have hq : 1 < normV w := one_lt_normV w
  have hN1 : 1 < normV w ^ (p * n) := Nat.one_lt_pow (Nat.mul_pos hpp hnpos).ne' hq
  have hN0 : normV w ^ (p * n) - 1 ≠ 0 := by omega
  have : NeZero ((normV w ^ (p * n) - 1 : ℕ) : Ω) := ⟨Nat.cast_ne_zero.2 hN0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (normV w ^ (p * n) - 1)
  have : FiniteDimensional E (IntermediateField.adjoin E {ζ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  let L₂ := IntermediateField.normalClosure E (IntermediateField.adjoin E {ζ}) Ω
  let L := L₁ ⊔ L₂
  have : FiniteDimensional E L := inferInstance
  have : IsGalois E L := inferInstance
  have hζL : ζ ∈ L := (le_sup_right : L₂ ≤ L)
    (IntermediateField.le_normalClosure _ (IntermediateField.mem_adjoin_simple_self E ζ))
  have hL₁L : L₁ ≤ L := le_sup_left
  obtain ⟨y, hy⟩ := exists_gen L

  have := hVn
  have hkey : ∀ σ : Weil h, (σ : G E Ω) ∈ L.fixingSubgroup → σ ∈ V := by
    intro σ hσ
    have hσζ : (σ : G E Ω) ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ ζ hζL
    obtain ⟨s, hs⟩ := dvd_deg_of_fix h (Nat.mul_pos hpp hnpos) hζ σ hσζ
    let τ : Weil h := ((φ ^ n) ^ s) ^ p
    have hτV : τ ∈ V := V.pow_index_mem _
    have hτdeg : deg τ = deg σ := by
      simp only [τ, deg_pow, deg_zpow, φ, deg_frob, hs]
      push_cast; ring
    have hτL : (τ : G E Ω) ∈ L₁.fixingSubgroup := by
      simp only [τ, Subgroup.coe_pow, Subgroup.coe_zpow]
      exact L₁.fixingSubgroup.pow_mem (L₁.fixingSubgroup.zpow_mem (by simpa using hφn) s) p
    have hO : ((σ * τ⁻¹ : Weil h) : G E Ω) ∈ O := by
      refine hfixO _ ?_
      have h1 : (σ : G E Ω) ∈ L₁.fixingSubgroup := IntermediateField.fixingSubgroup_le hL₁L hσ
      simpa using L₁.fixingSubgroup.mul_mem h1 (L₁.fixingSubgroup.inv_mem hτL)
    have hdeg0 : deg (σ * τ⁻¹) = 0 := by rw [deg_mul, deg_inv, hτdeg, add_neg_cancel]
    have := V.mul_mem (hOV _ hdeg0 hO) hτV
    simpa using this

  let D := Dec (F := E) A
  let M : Subgroup (G E Ω) := L.fixingSubgroup
  have hMn : M.Normal := (InfiniteGalois.normal_iff_isGalois L).2 inferInstance
  let π : G E Ω →* G E Ω ⧸ M := QuotientGroup.mk' M
  let Kt : Subgroup D := (V.map (π.comp (Weil h).subtype)).comap (π.comp D.subtype)
  have hmemKt : ∀ d : D, d ∈ Kt ↔ ∃ τ ∈ V, π τ = π d := by
    intro d
    simp [Kt, Subgroup.mem_comap, Subgroup.mem_map]
  have hMKt : ∀ d : D, (d : G E Ω) ∈ M → d ∈ Kt := fun d hd ↦
    (hmemKt d).2 ⟨1, V.one_mem, by
      rw [OneMemClass.coe_one, map_one, eq_comm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hd⟩
  have hWeilKt : ∀ σ : Weil h, (⟨σ, Weil_le_Dec h σ.2⟩ : D) ∈ Kt ↔ σ ∈ V := by
    intro σ
    rw [hmemKt]
    constructor
    · rintro ⟨τ, hτ, hπ⟩
      have hm : ((τ⁻¹ * σ : Weil h) : G E Ω) ∈ M := by
        have := (QuotientGroup.eq (s := M)).1 hπ
        simpa using this
      have := V.mul_mem hτ (hkey _ hm)
      simpa using this
    · intro hσ
      exact ⟨σ, hσ, rfl⟩
  have hdens : ∀ d : D, ∃ ρ : Weil h, π ρ = π d := by
    intro d
    obtain ⟨ρ, hρW, hρy⟩ := GlobalTheory.T.weilGroupAtPlace_dense_in_decompositionGroup E Ω A w h d d.2 y
    refine ⟨⟨ρ, hρW⟩, ?_⟩
    show π ρ = π d
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    apply hy
    rw [AlgEquiv.mul_apply, ← hρy, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hKtn : Kt.Normal := by
    constructor
    intro k hk d
    rw [hmemKt] at hk ⊢
    obtain ⟨τ, hτ, hπ⟩ := hk
    obtain ⟨ρ, hρ⟩ := hdens d
    refine ⟨ρ * τ * ρ⁻¹, hVn.conj_mem τ hτ ρ, ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hπ, hρ]
  have := hKtn
  let f : Weil h →* D ⧸ Kt := (QuotientGroup.mk' Kt).comp (Subgroup.inclusion (Weil_le_Dec h))
  have hfsurj : Function.Surjective f := by
    intro q
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective Kt q
    obtain ⟨ρ, hρ⟩ := hdens d
    refine ⟨ρ, ?_⟩
    show (QuotientGroup.mk' Kt) (Subgroup.inclusion _ ρ) = QuotientGroup.mk' Kt d
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    refine hMKt _ ?_
    have := (QuotientGroup.eq (s := M)).1 hρ
    simpa using this
  have hfker : f.ker = V := by
    ext σ
    rw [MonoidHom.mem_ker]
    show QuotientGroup.mk' Kt (Subgroup.inclusion _ σ) = 1 ↔ σ ∈ V
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hWeilKt σ
  have hcard : Nat.card (D ⧸ Kt) = p := by
    have : Nat.card (D ⧸ Kt) = f.ker.index :=
      (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hfsurj).toEquiv).symm
    rw [this, hfker]
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let e : D ⧸ Kt ≃* rootsOfUnity p ℂ := mulEquivOfPrimeCardEq hcard (Complex.card_rootsOfUnity p)
  let χ : D →* ℂˣ := (rootsOfUnity p ℂ).subtype.comp (e.toMonoidHom.comp (QuotientGroup.mk' Kt))
  have hχ : ∀ d : D, χ d = 1 ↔ d ∈ Kt := by
    intro d
    simp only [χ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
      OneMemClass.coe_eq_one, MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  refine ⟨y, χ, fun d hd ↦ (hχ d).2 (hMKt d (hy _ hd)), fun σ ↦ ?_⟩
  rw [hχ]
  exact (hWeilKt σ).symm
end Main
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
open ComplexConjugate
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
theorem solution {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w)
    (V : Subgroup (Weil h)) (hVn : V.Normal) (hp : V.index.Prime) (hV : SmoothSub V) :
    ∃ (y : Ω) (χ : Dec (F := E) A →* ℂˣ), (∀ d : Dec (F := E) A, (d : G E Ω) y = y → χ d = 1) ∧
      ∀ σ : Weil h, σ ∈ V ↔ χ ⟨σ, Weil_le_Dec h σ.2⟩ = 1 := by
  exact Loc.exists_localChar h V hVn hp hV
