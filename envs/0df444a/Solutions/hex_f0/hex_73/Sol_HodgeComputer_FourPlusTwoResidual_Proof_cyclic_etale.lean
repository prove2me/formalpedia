-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cyclic_etale
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:59:35.024446+00:00
-- url     : https://prove2.me/submissions/01c830bc-e96b-4d06-a648-7968cc7781e0

import Definitions.hex_51.hex_a3.Def_HodgeComputerFPT_Cyclic_Algebra
import Definitions.hex_49.hex_a6.Def_HodgeComputerFormal_CechDeRham_Local
import Theorems.hex_e7.hex_2b.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_algebra_props
import Theorems.hex_9e.hex_ae.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_deck_props
import Mathlib.RingTheory.Etale.Kaehler

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section EtaleProofs

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type u} [CommRing A] [Algebra K A] {h : A}

private lemma CubicExt.uElem_cube {A : Type u} [CommRing A] {h : A} :
    (CubicExt.uElem (h := h)) ^ 3 = -algebraMap A (CubicExt h) h :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.uElem_cube

private lemma CubicExt.uElem_cube_add_h {A : Type u} [CommRing A] {h : A} :
    (CubicExt.uElem (h := h)) ^ 3 + algebraMap A (CubicExt h) h = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.uElem_cube_add_h

private lemma CubicExt.mk_eq_decomp {A : Type u} [CommRing A] {h : A} (x : CubicExt h) :
    x = algebraMap A (CubicExt h) x.p0 +
        algebraMap A (CubicExt h) x.p1 * CubicExt.uElem +
        algebraMap A (CubicExt h) x.p2 * CubicExt.uElem ^ 2 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.mk_eq_decomp x

private lemma zeta_ne_one {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ≠ 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.zeta_ne_one hζ

private lemma D_ofBase_h {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A] {h : A} :
    KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (h := h) h) =
      -((3 : CubicExt h) * CubicExt.uElem ^ 2) •
        KaehlerDifferential.D K (CubicExt h) CubicExt.uElem :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.D_ofBase_h

/-- When `h` and `3` are units in `A`, `CubicExt h = A[u]/(u³ + h)` is **formally étale**
over `A` (elementary Hensel lift in 30 lines!). -/
theorem CubicExt.formallyEtale_of_isUnit {A : Type u} [CommRing A] {h : A}
    (h3A : IsUnit (3 : A)) (hu : IsUnit h) :
    Algebra.FormallyEtale A (CubicExt h) := by
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro C _ _ I hI
  have hI_sq : ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := fun x hx y hy => by
    have hmem : x * y ∈ I ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hx hy
    rwa [hI, Ideal.mem_bot] at hmem
  have h3_unit : IsUnit (3 : C) := by
    simpa [map_ofNat] using h3A.map (algebraMap A C)
  have hhC_unit : IsUnit (algebraMap A C h) := hu.map (algebraMap A C)
  -- Helper: any `c ∈ C` with `c³ + h = 0` determines an `A`-alg hom `CubicExt h →ₐ[A] C`!
  have hmk_alg : ∀ (c : C) (hc : c ^ 3 + algebraMap A C h = 0),
      ∃ f : CubicExt h →ₐ[A] C, f CubicExt.uElem = c := fun c hc => by
    have hc3 : c ^ 3 = -algebraMap A C h := eq_neg_of_add_eq_zero_left hc
    have hc4 : c ^ 4 = -(algebraMap A C h * c) := by rw [pow_succ, hc3]; ring
    refine ⟨{
      toFun := fun x => algebraMap A C x.p0 + algebraMap A C x.p1 * c + algebraMap A C x.p2 * c ^ 2
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun x y => by simp only [CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2, map_add]; ring
      map_mul' := fun x y => by
        simp only [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, map_sub, map_add, map_mul]
        have hexp :
            (algebraMap A C x.p0 + algebraMap A C x.p1 * c + algebraMap A C x.p2 * c ^ 2) *
              (algebraMap A C y.p0 + algebraMap A C y.p1 * c + algebraMap A C y.p2 * c ^ 2) =
            (algebraMap A C x.p0 * algebraMap A C y.p0 +
              c ^ 3 * (algebraMap A C x.p1 * algebraMap A C y.p2 + algebraMap A C x.p2 * algebraMap A C y.p1)) +
            (algebraMap A C x.p0 * algebraMap A C y.p1 + algebraMap A C x.p1 * algebraMap A C y.p0) * c +
              c ^ 4 * (algebraMap A C x.p2 * algebraMap A C y.p2) +
            (algebraMap A C x.p0 * algebraMap A C y.p2 + algebraMap A C x.p1 * algebraMap A C y.p1 +
              algebraMap A C x.p2 * algebraMap A C y.p0) * c ^ 2 := by ring
        rw [hexp, hc3, hc4]; ring
      commutes' := fun a => by
        change algebraMap A C a + algebraMap A C 0 * c + algebraMap A C 0 * c ^ 2 = algebraMap A C a
        simp }, by simp [CubicExt.uElem]⟩
  constructor
  · -- Injectivity of `(mkₐ A I).comp`
    intro f₁ f₂ hf
    let c₁ := f₁ CubicExt.uElem
    let c₂ := f₂ CubicExt.uElem
    have hc1 : c₁ ^ 3 + algebraMap A C h = 0 := by
      have := congrArg f₁ (CubicExt.uElem_cube_add_h (h := h))
      rw [map_add, map_pow, map_zero, AlgHom.commutes] at this
      exact this
    have hc2 : c₂ ^ 3 + algebraMap A C h = 0 := by
      have := congrArg f₂ (CubicExt.uElem_cube_add_h (h := h))
      rw [map_add, map_pow, map_zero, AlgHom.commutes] at this
      exact this
    have hdiff_mem : c₁ - c₂ ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact AlgHom.congr_fun hf CubicExt.uElem
    have hdiff_sq : (c₁ - c₂) ^ 2 = 0 := by rw [sq]; exact hI_sq _ hdiff_mem _ hdiff_mem
    have hcube : 3 * c₂ ^ 2 * (c₁ - c₂) = 0 := by
      calc
        3 * c₂ ^ 2 * (c₁ - c₂)
          = (c₂ + (c₁ - c₂)) ^ 3 - c₂ ^ 3 - (3 * c₂ + (c₁ - c₂)) * (c₁ - c₂) ^ 2 := by ring
        _ = (c₁ ^ 3 + algebraMap A C h) - (c₂ ^ 3 + algebraMap A C h) -
              (3 * c₂ + (c₁ - c₂)) * 0 := by rw [hdiff_sq]; ring
        _ = 0 := by rw [hc1, hc2]; ring
    have hc2_unit : IsUnit c₂ := by
      have hcu : IsUnit (c₂ ^ 3) := by
        rw [eq_neg_of_add_eq_zero_left hc2]; exact hhC_unit.neg
      exact (isUnit_pow_iff (by norm_num : 3 ≠ 0)).mp hcu
    have h3c2_unit : IsUnit (3 * c₂ ^ 2) := h3_unit.mul (hc2_unit.pow 2)
    have hc_eq : c₁ = c₂ := sub_eq_zero.mp (h3c2_unit.mul_right_eq_zero.mp hcube)
    ext x
    rw [CubicExt.mk_eq_decomp x]
    simp only [map_add, map_mul, map_pow, AlgHom.commutes]
    rw [show f₁ CubicExt.uElem = c₁ from rfl, show f₂ CubicExt.uElem = c₂ from rfl, hc_eq]
  · -- Surjectivity of `(mkₐ A I).comp`: Hensel lift `c = c₀ + δ`!
    intro g
    obtain ⟨c₀, hc₀⟩ := Ideal.Quotient.mk_surjective (g CubicExt.uElem)
    let ε : C := c₀ ^ 3 + algebraMap A C h
    have hε_mem : ε ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hg := congrArg g (CubicExt.uElem_cube_add_h (h := h))
      change Ideal.Quotient.mk I (c₀ ^ 3 + algebraMap A C h) = 0
      rw [map_add, map_pow, hc₀]
      have : Ideal.Quotient.mk I (algebraMap A C h) = g (algebraMap A (CubicExt h) h) := by
        rw [AlgHom.commutes]; rfl
      rw [this, ← map_pow, ← map_add, hg, map_zero]
    have hε_sq : ε ^ 2 = 0 := by rw [sq]; exact hI_sq _ hε_mem _ hε_mem
    -- `-h` is a unit, so `c₀^3 = -h + ε` is a unit, hence `c₀` and `3 c₀^2` are units!
    have hnegh_unit : IsUnit (-algebraMap A C h) := hhC_unit.neg
    let u_nh : Cˣ := hnegh_unit.unit
    have hc₀3_unit : IsUnit (c₀ ^ 3) := by
      refine IsUnit.of_mul_eq_one ((↑u_nh⁻¹ : C) * (1 - (↑u_nh⁻¹ : C) * ε)) ?_
      have hc₀3 : c₀ ^ 3 = (u_nh : C) + ε := by
        change c₀ ^ 3 = -algebraMap A C h + (c₀ ^ 3 + algebraMap A C h); ring
      rw [hc₀3]
      calc
        ((u_nh : C) + ε) * ((↑u_nh⁻¹ : C) * (1 - (↑u_nh⁻¹ : C) * ε))
          = ((u_nh : C) * (↑u_nh⁻¹ : C)) * (1 - (↑u_nh⁻¹ : C) * ε) +
            (↑u_nh⁻¹ : C) * ε - (↑u_nh⁻¹ : C) ^ 2 * ε ^ 2 := by ring
        _ = 1 * (1 - (↑u_nh⁻¹ : C) * ε) + (↑u_nh⁻¹ : C) * ε - (↑u_nh⁻¹ : C) ^ 2 * 0 := by
          rw [Units.mul_inv, hε_sq]
        _ = 1 := by ring
    have hc₀_unit : IsUnit c₀ := (isUnit_pow_iff (by norm_num : 3 ≠ 0)).mp hc₀3_unit
    let u3 : Cˣ := (h3_unit.mul (hc₀_unit.pow 2)).unit
    let δ : C := -((↑u3⁻¹ : C) * ε)
    have hδ_mem : δ ∈ I := I.neg_mem (I.mul_mem_left _ hε_mem)
    have hδ_sq : δ ^ 2 = 0 := by rw [sq]; exact hI_sq _ hδ_mem _ hδ_mem
    have h3δ : 3 * c₀ ^ 2 * δ = -ε := by
      have hu3_val : (u3 : C) = 3 * c₀ ^ 2 := rfl
      calc
        3 * c₀ ^ 2 * δ = -(((u3 : C) * (↑u3⁻¹ : C)) * ε) := by rw [hu3_val]; dsimp only [δ]; ring
        _ = -(1 * ε) := by rw [Units.mul_inv]
        _ = -ε := by ring
    have hc_eq : (c₀ + δ) ^ 3 + algebraMap A C h = 0 := by
      calc
        (c₀ + δ) ^ 3 + algebraMap A C h
          = ε + 3 * c₀ ^ 2 * δ + (3 * c₀ + δ) * δ ^ 2 := by dsimp only [ε]; ring
        _ = ε + (-ε) + (3 * c₀ + δ) * 0 := by rw [h3δ, hδ_sq]
        _ = 0 := by ring
    obtain ⟨f, hf_u⟩ := hmk_alg (c₀ + δ) hc_eq
    refine ⟨f, ?_⟩
    ext x
    rw [CubicExt.mk_eq_decomp x]
    simp only [map_add, map_mul, map_pow, AlgHom.commutes]
    have hu_eq : ((Ideal.Quotient.mkₐ A I).comp f) CubicExt.uElem = g CubicExt.uElem := by
      change Ideal.Quotient.mk I (f CubicExt.uElem) = g CubicExt.uElem
      rw [hf_u, map_add, hc₀, Ideal.Quotient.eq_zero_iff_mem.mpr hδ_mem, add_zero]
    rw [hu_eq]

/-- Free rank-3 `A`-linear decomposition of `Ω^p_{CubicExt h / K}` when `IsUnit h`:
`Ω^p_{A/K} × Ω^p_{A/K} × Ω^p_{A/K} ≃ₗ[A] Ω^p_{CubicExt h / K}` sending
`(ω₀, ω₁, ω₂) ↦ ofBase ω₀ + u • ofBase ω₁ + u² • ofBase ω₂`! -/
def etaleDeRhamTripleEquiv (hu : IsUnit h) (p : ℕ) :
    (deRhamModule K A p × deRhamModule K A p × deRhamModule K A p) ≃ₗ[A]
      deRhamModule K (CubicExt h) p := by
  have h3A : IsUnit (3 : A) := by
    have h3K : IsUnit (3 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa [map_ofNat] using h3K.map (algebraMap K A)
  haveI : Algebra.FormallyEtale A (CubicExt h) := CubicExt.formallyEtale_of_isUnit h3A hu
  let eTriple : (deRhamModule K A p × deRhamModule K A p × deRhamModule K A p) ≃ₗ[A]
      (CubicExt h ⊗[A] deRhamModule K A p) :=
    LinearEquiv.ofLinearMap
      { toFun := fun t =>
          (1 : CubicExt h) ⊗ₜ[A] t.1 +
          CubicExt.uElem ⊗ₜ[A] t.2.1 +
          (CubicExt.uElem ^ 2) ⊗ₜ[A] t.2.2
        map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add]; abel
        map_smul' := fun a x => by
          simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, TensorProduct.tmul_smul,
            smul_add] }
      (TensorProduct.lift
        { toFun := fun b =>
            { toFun := fun ω => (b.p0 • ω, b.p1 • ω, b.p2 • ω)
              map_add' := fun ω₁ ω₂ =>
                Prod.ext (smul_add _ _ _) (Prod.ext (smul_add _ _ _) (smul_add _ _ _))
              map_smul' := fun a ω =>
                Prod.ext (smul_comm _ _ _) (Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)) }
          map_add' := fun b₁ b₂ => LinearMap.ext fun ω =>
            Prod.ext (add_smul _ _ _) (Prod.ext (add_smul _ _ _) (add_smul _ _ _))
          map_smul' := fun a b => LinearMap.ext fun ω => by
            have hp0 : (a • b).p0 = a * b.p0 := by
              change (CubicExt.ofBaseRingHom a * b).p0 = a * b.p0
              simp [CubicExt.ofBaseRingHom]
            have hp1 : (a • b).p1 = a * b.p1 := by
              change (CubicExt.ofBaseRingHom a * b).p1 = a * b.p1
              simp [CubicExt.ofBaseRingHom]
            have hp2 : (a • b).p2 = a * b.p2 := by
              change (CubicExt.ofBaseRingHom a * b).p2 = a * b.p2
              simp [CubicExt.ofBaseRingHom]
            exact Prod.ext (by change (a • b).p0 • ω = a • b.p0 • ω; rw [hp0, mul_smul])
              (Prod.ext (by change (a • b).p1 • ω = a • b.p1 • ω; rw [hp1, mul_smul])
                (by change (a • b).p2 • ω = a • b.p2 • ω; rw [hp2, mul_smul])) })
      (by
        apply TensorProduct.ext'
        intro b ω
        simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
        congr 1
        conv_rhs => rw [CubicExt.mk_eq_decomp b]
        simp only [Algebra.smul_def, mul_comm, one_mul])
      (by
        refine LinearMap.ext fun ⟨ω₀, ω₁, ω₂⟩ => ?_
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          map_add, TensorProduct.lift.tmul, CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2,
          CubicExt.uElem, pow_two, CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2,
          one_smul, zero_smul, mul_zero, mul_one, sub_zero, add_zero, zero_add, Prod.mk_add_mk])
  exact eTriple.trans ((deRhamModuleBaseChange K A (CubicExt h) p).restrictScalars A)

lemma etaleDeRhamTripleEquiv_apply (hu : IsUnit h) (p : ℕ)
    (ω₀ ω₁ ω₂ : deRhamModule K A p) :
    etaleDeRhamTripleEquiv (K := K) hu p (ω₀, ω₁, ω₂) =
      deRhamMap (CubicExt.ofBase (K := K) (h := h)) p ω₀ +
      CubicExt.uElem (h := h) • deRhamMap (CubicExt.ofBase (K := K) (h := h)) p ω₁ +
      ((CubicExt.uElem (h := h)) ^ 2) • deRhamMap (CubicExt.ofBase (K := K) (h := h)) p ω₂ := by
  have h3A : IsUnit (3 : A) := by
    have h3K : IsUnit (3 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa [map_ofNat] using h3K.map (algebraMap K A)
  have : Algebra.FormallyEtale A (CubicExt h) := CubicExt.formallyEtale_of_isUnit h3A hu
  change deRhamModuleBaseChangeFwd K A (CubicExt h) p
      ((1 : CubicExt h) ⊗ₜ[A] ω₀ + CubicExt.uElem ⊗ₜ[A] ω₁ + (CubicExt.uElem ^ 2) ⊗ₜ[A] ω₂) = _
  rw [map_add, map_add, deRhamModuleBaseChangeFwd_tmul, deRhamModuleBaseChangeFwd_tmul,
      deRhamModuleBaseChangeFwd_tmul, one_smul]
  rfl

lemma etaleTrFwd_bijective (hu : IsUnit h) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    Function.Bijective (smoothTrFwd (K := K) (A := A) (h := h) ζ hζ p) := by
  let B := CubicExt h
  let f := CubicExt.ofBase (K := K) (h := h)
  let fwd := smoothTrFwd (K := K) (A := A) (h := h) ζ hζ p
  have hdeck_triple : ∀ (ω₀ ω₁ ω₂ : deRhamModule K A p),
      (deckDeRhamChain ζ hζ).f (Int.ofNat p) (etaleDeRhamTripleEquiv hu p (ω₀, ω₁, ω₂)) =
        etaleDeRhamTripleEquiv hu p (ω₀, ζ • ω₁, ζ ^ 2 • ω₂) := fun ω₀ ω₁ ω₂ => by
    rw [etaleDeRhamTripleEquiv_apply, etaleDeRhamTripleEquiv_apply]
    apply Subtype.ext
    have hfix : ∀ α : deRhamModule K A p, deckDeRhamAlg ζ hζ (deRhamMap f p α).1 = (deRhamMap f p α).1 :=
      fun α => by
        change ((deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom).comp
            (deRhamAlgMap f)) α.1 = deRhamAlgMap f α.1
        rw [← deRhamAlgMap_comp, CubicExt.deckAut_comp_ofBase]
    change deckDeRhamAlg ζ hζ
      ((deRhamMap f p ω₀).1 + CubicExt.uElem • (deRhamMap f p ω₁).1 +
        CubicExt.uElem ^ 2 • (deRhamMap f p ω₂).1) =
      (deRhamMap f p ω₀).1 + CubicExt.uElem • (deRhamMap f p (ζ • ω₁)).1 +
        CubicExt.uElem ^ 2 • (deRhamMap f p (ζ ^ 2 • ω₂)).1
    simp only [map_add, deckDeRhamAlg_smul, map_pow, CubicExt.deckAut_uElem, hfix, smul_pow,
      map_smul, Submodule.coe_smul_of_tower, smul_assoc, smul_comm ζ (CubicExt.uElem (h := h)),
      smul_comm (ζ ^ 2) ((CubicExt.uElem (h := h)) ^ 2)]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h1 : etaleDeRhamTripleEquiv hu p (x, 0, 0) = etaleDeRhamTripleEquiv hu p (y, 0, 0) := by
      simp only [etaleDeRhamTripleEquiv_apply, map_zero, smul_zero, add_zero]
      exact congrArg Subtype.val hxy
    exact congrArg Prod.fst ((etaleDeRhamTripleEquiv hu p).injective h1)
  · rintro ⟨ω, heig⟩
    obtain ⟨⟨ω₀, ω₁, ω₂⟩, hω⟩ := (etaleDeRhamTripleEquiv hu p).surjective ω
    have h1 := (mem_eigenSubmodule_iff (deRhamComplex K B) (deckDeRhamChain ζ hζ) 1
      (Int.ofNat p) ω).mp heig
    rw [one_smul, ← hω, hdeck_triple] at h1
    have htup := (etaleDeRhamTripleEquiv hu p).injective h1
    have hω1 : ζ • ω₁ = ω₁ := congrArg (fun t => t.2.1) htup
    have hω2 : ζ ^ 2 • ω₂ = ω₂ := congrArg (fun t => t.2.2) htup
    have hζne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (zeta_ne_one hζ)
    have hζ2ne : ζ ^ 2 - 1 ≠ 0 := by
      intro h0
      have hsq : ζ ^ 2 = 1 := sub_eq_zero.mp h0
      have : ζ + 2 = 0 := by linear_combination hζ - hsq
      have hζv : ζ = -2 := eq_neg_of_add_eq_zero_left this
      rw [hζv] at hsq; norm_num at hsq
    have h10 : ω₁ = 0 := by
      have : (ζ - 1) • ω₁ = 0 := by
        rw [← algebraMap_smul A (ζ - 1), map_sub, map_one, sub_smul, one_smul,
            algebraMap_smul, hω1, sub_self]
      have := congrArg ((ζ - 1)⁻¹ • ·) this
      rwa [smul_smul, inv_mul_cancel₀ hζne, one_smul, smul_zero] at this
    have h20 : ω₂ = 0 := by
      have : (ζ ^ 2 - 1) • ω₂ = 0 := by
        rw [← algebraMap_smul A (ζ ^ 2 - 1), map_sub, map_one, sub_smul, one_smul,
            algebraMap_smul, hω2, sub_self]
      have := congrArg ((ζ ^ 2 - 1)⁻¹ • ·) this
      rwa [smul_smul, inv_mul_cancel₀ hζ2ne, one_smul, smul_zero] at this
    refine ⟨ω₀, Subtype.ext ?_⟩
    change (fwd ω₀).1 = ω
    rw [← hω, h10, h20, etaleDeRhamTripleEquiv_apply]
    simp only [fwd, map_zero, smul_zero, add_zero]
    rfl

/-- On `CubicExt h` with `IsUnit h`, `d(u) = (1/3) (h⁻¹ u) • d(h)`! -/
lemma D_uElem_eq_of_isUnit (hu : IsUnit h) :
    KaehlerDifferential.D K (CubicExt h) (CubicExt.uElem (h := h)) =
      (3 : K)⁻¹ • (CubicExt.uElem (h := h) * CubicExt.ofBase (K := K) (h := h) (↑hu.unit⁻¹ : A)) •
        KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (h := h) h) := by
  rw [D_ofBase_h (K := K) (h := h), smul_smul,
      ← algebraMap_smul (CubicExt h) (3 : K)⁻¹, smul_smul]
  have hcoeff : algebraMap K (CubicExt h) (3 : K)⁻¹ *
      (CubicExt.uElem (h := h) * CubicExt.ofBase (K := K) (h := h) (↑hu.unit⁻¹ : A) *
        -((3 : CubicExt h) * (CubicExt.uElem (h := h)) ^ 2)) = 1 := by
    have h3ne : (3 : K) ≠ 0 := by norm_num
    have h3 : algebraMap K (CubicExt h) (3 : K)⁻¹ * (3 : CubicExt h) = 1 := by
      rw [← map_ofNat (algebraMap K (CubicExt h)) 3, ← map_mul, inv_mul_cancel₀ h3ne, map_one]
    have hu3 : (CubicExt.uElem (h := h)) ^ 3 = -(CubicExt.ofBase (K := K) (h := h) h) := CubicExt.uElem_cube
    have hhh : CubicExt.ofBase (K := K) (h := h) h * CubicExt.ofBase (K := K) (h := h) (↑hu.unit⁻¹ : A) = 1 := by
      rw [← map_mul, show h * (↑hu.unit⁻¹ : A) = 1 from hu.unit.mul_inv, map_one]
    calc
      algebraMap K (CubicExt h) (3 : K)⁻¹ *
          (CubicExt.uElem (h := h) * CubicExt.ofBase (K := K) (h := h) (↑hu.unit⁻¹ : A) *
            -((3 : CubicExt h) * (CubicExt.uElem (h := h)) ^ 2))
        = (algebraMap K (CubicExt h) (3 : K)⁻¹ * (3 : CubicExt h)) *
          (-((CubicExt.uElem (h := h)) ^ 3) * CubicExt.ofBase (K := K) (h := h) (↑hu.unit⁻¹ : A)) := by ring
      _ = 1 * (CubicExt.ofBase (K := K) (h := h) h * CubicExt.ofBase (K := K) (h := h) (↑hu.unit⁻¹ : A)) := by
          rw [h3, hu3, neg_neg]
      _ = 1 := by rw [one_mul, hhh]
  rw [hcoeff, one_smul]

lemma twistedDiff_comp_eq_zero (hu : IsUnit h) (p : ℕ) :
    (twistedDiff (K := K) hu (p + 1)).comp (twistedDiff (K := K) hu p) = 0 := by
  let B := CubicExt h
  let f := CubicExt.ofBase (K := K) (h := h)
  -- Check via the injective embedding `ω ↦ u • deRhamMap f p ω` into `deRhamComplex K B`!
  have hcomm : ∀ (q : ℕ) (ω : deRhamModule K A q),
      deRhamDiff K B q (CubicExt.uElem (h := h) • deRhamMap f q ω) =
        CubicExt.uElem (h := h) • deRhamMap f (q + 1) (twistedDiff hu q ω) := fun q ω => by
    apply Subtype.ext
    change deRhamTotalDiff K B (CubicExt.uElem (h := h) • (deRhamMap f q ω).1) =
      CubicExt.uElem (h := h) • deRhamAlgMap f
        (deRhamTotalDiff K A ω.1 +
          (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * ω.1))
    rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes,
        ← Algebra.smul_def, D_uElem_eq_of_isUnit hu,
        ← algebraMap_smul B (3 : K)⁻¹, LinearMap.map_smul, LinearMap.map_smul,
        algebraMap_smul B (3 : K)⁻¹,
        map_add, map_smul, map_mul, deRhamAlgMap_totalDiff,
        Algebra.smul_def (↑hu.unit⁻¹ : A), map_mul, deRhamAlgMap_algebraMap,
        deRhamAlgMap_ι, kaehlerMap_D, ← Algebra.smul_def, smul_add]
    rw [add_comm]
    congr 1
    rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_smul,
        smul_comm (3 : K)⁻¹ (CubicExt.uElem (h := h))]
    rfl
  refine LinearMap.ext fun ω => ?_
  have h0 : CubicExt.uElem (h := h) • deRhamMap f (p + 2) (twistedDiff hu (p + 1) (twistedDiff hu p ω)) = 0 := by
    rw [← hcomm (p + 1), ← hcomm p,
        show deRhamDiff K B (p + 1) (deRhamDiff K B p _) = 0 from
          LinearMap.congr_fun (deRhamDiff_comp_eq_zero K B p) _]
  have h1 : etaleDeRhamTripleEquiv hu (p + 2) (0, twistedDiff hu (p + 1) (twistedDiff hu p ω), 0) =
      etaleDeRhamTripleEquiv hu (p + 2) (0, 0, 0) := by
    simp only [etaleDeRhamTripleEquiv_apply, map_zero, smul_zero, zero_add, add_zero]
    exact h0
  exact congrArg (fun t => t.2.1) ((etaleDeRhamTripleEquiv hu (p + 2)).injective h1)

lemma etaleTwistedFwd_bijective (hu : IsUnit h) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    Function.Bijective (etaleTwistedFwd (K := K) (A := A) (h := h) ζ hζ p) := by
  let B := CubicExt h
  let f := CubicExt.ofBase (K := K) (h := h)
  let fwd := etaleTwistedFwd (K := K) (A := A) (h := h) ζ hζ p
  have hdeck_triple : ∀ (ω₀ ω₁ ω₂ : deRhamModule K A p),
      (deckDeRhamChain ζ hζ).f (Int.ofNat p) (etaleDeRhamTripleEquiv hu p (ω₀, ω₁, ω₂)) =
        etaleDeRhamTripleEquiv hu p (ω₀, ζ • ω₁, ζ ^ 2 • ω₂) := fun ω₀ ω₁ ω₂ => by
    rw [etaleDeRhamTripleEquiv_apply, etaleDeRhamTripleEquiv_apply]
    apply Subtype.ext
    have hfix : ∀ α : deRhamModule K A p, deckDeRhamAlg ζ hζ (deRhamMap f p α).1 = (deRhamMap f p α).1 :=
      fun α => by
        change ((deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom).comp
            (deRhamAlgMap f)) α.1 = deRhamAlgMap f α.1
        rw [← deRhamAlgMap_comp, CubicExt.deckAut_comp_ofBase]
    change deckDeRhamAlg ζ hζ
      ((deRhamMap f p ω₀).1 + CubicExt.uElem (h := h) • (deRhamMap f p ω₁).1 +
        (CubicExt.uElem (h := h)) ^ 2 • (deRhamMap f p ω₂).1) =
      (deRhamMap f p ω₀).1 + CubicExt.uElem (h := h) • (deRhamMap f p (ζ • ω₁)).1 +
        (CubicExt.uElem (h := h)) ^ 2 • (deRhamMap f p (ζ ^ 2 • ω₂)).1
    simp only [map_add, deckDeRhamAlg_smul, map_pow, CubicExt.deckAut_uElem, hfix, smul_pow,
      map_smul, Submodule.coe_smul_of_tower, smul_assoc, smul_comm ζ (CubicExt.uElem (h := h)),
      smul_comm (ζ ^ 2) ((CubicExt.uElem (h := h)) ^ 2)]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h1 : etaleDeRhamTripleEquiv hu p (0, x, 0) = etaleDeRhamTripleEquiv hu p (0, y, 0) := by
      simp only [etaleDeRhamTripleEquiv_apply, map_zero, smul_zero, zero_add, add_zero]
      exact congrArg Subtype.val hxy
    exact congrArg (fun t => t.2.1) ((etaleDeRhamTripleEquiv hu p).injective h1)
  · rintro ⟨ω, heig⟩
    obtain ⟨⟨ω₀, ω₁, ω₂⟩, hω⟩ := (etaleDeRhamTripleEquiv hu p).surjective ω
    have h1 := (mem_eigenSubmodule_iff (deRhamComplex K B) (deckDeRhamChain ζ hζ) ζ
      (Int.ofNat p) ω).mp heig
    rw [← hω, hdeck_triple] at h1
    have hω_smul : (ζ • etaleDeRhamTripleEquiv hu p (ω₀, ω₁, ω₂) : deRhamModule K B p) =
        etaleDeRhamTripleEquiv hu p (ζ • ω₀, ζ • ω₁, ζ • ω₂) := by
      rw [← algebraMap_smul A ζ, ← map_smul]; rfl
    have h1' : etaleDeRhamTripleEquiv hu p (ω₀, ζ • ω₁, ζ ^ 2 • ω₂) =
        etaleDeRhamTripleEquiv hu p (ζ • ω₀, ζ • ω₁, ζ • ω₂) := h1.trans hω_smul
    have htup := (etaleDeRhamTripleEquiv hu p).injective h1'
    have hω0 : ω₀ = ζ • ω₀ := congrArg Prod.fst htup
    have hω2 : ζ ^ 2 • ω₂ = ζ • ω₂ := congrArg (fun t => t.2.2) htup
    have hζne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (zeta_ne_one hζ)
    have hζ0ne : ζ ≠ 0 := by intro h0; subst h0; norm_num at hζ
    have h00 : ω₀ = 0 := by
      have : (ζ - 1) • ω₀ = 0 := by
        rw [← algebraMap_smul A (ζ - 1), map_sub, map_one, sub_smul, one_smul,
            algebraMap_smul, ← hω0, sub_self]
      have := congrArg ((ζ - 1)⁻¹ • ·) this
      rwa [smul_smul, inv_mul_cancel₀ hζne, one_smul, smul_zero] at this
    have h20 : ω₂ = 0 := by
      have : (ζ * (ζ - 1)) • ω₂ = 0 := by
        rw [mul_sub, mul_one, ← sq, ← algebraMap_smul A (ζ ^ 2 - ζ), map_sub, sub_smul,
            algebraMap_smul, algebraMap_smul, hω2, sub_self]
      have := congrArg ((ζ * (ζ - 1))⁻¹ • ·) this
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hζ0ne hζne), one_smul, smul_zero] at this
    refine ⟨ω₁, Subtype.ext ?_⟩
    change (fwd ω₁).1 = ω
    rw [← hω, h00, h20, etaleDeRhamTripleEquiv_apply]
    simp only [fwd, map_zero, smul_zero, zero_add, add_zero]
    rfl

lemma etaleTwistedFwd_comm (hu : IsUnit h) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    ((eigenComplex (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat p)).comp
        (etaleTwistedFwd (K := K) (A := A) (h := h) ζ hζ p) =
      (etaleTwistedFwd (K := K) (A := A) (h := h) ζ hζ (p + 1)).comp (twistedDiff (K := K) hu p) :=
  LinearMap.ext fun ω => Subtype.ext (Subtype.ext (by
        let B := CubicExt h
        let f := CubicExt.ofBase (K := K) (h := h)
        change deRhamTotalDiff K B (CubicExt.uElem (h := h) • (deRhamMap f p ω).1) =
          CubicExt.uElem (h := h) • deRhamAlgMap f
            (deRhamTotalDiff K A ω.1 +
              (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * ω.1))
        rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes,
            ← Algebra.smul_def, D_uElem_eq_of_isUnit hu,
            ← algebraMap_smul B (3 : K)⁻¹, LinearMap.map_smul, LinearMap.map_smul,
            algebraMap_smul B (3 : K)⁻¹,
            map_add, map_smul, map_mul, deRhamAlgMap_totalDiff,
            Algebra.smul_def (↑hu.unit⁻¹ : A), map_mul, deRhamAlgMap_algebraMap,
            deRhamAlgMap_ι, kaehlerMap_D, ← Algebra.smul_def, smul_add]
        rw [add_comm]
        congr 1
        rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_smul,
            smul_comm (3 : K)⁻¹ (CubicExt.uElem (h := h))]
        rfl))

end EtaleProofs

end FptCyclicHomotopy

end

universe u

theorem solution : FptCyclicHomotopy.CyclicEtaleProp.{u} where
  formallyEtale_of_isUnit := @FptCyclicHomotopy.CubicExt.formallyEtale_of_isUnit.{u}
  etaleTrFwd_bijective := @FptCyclicHomotopy.etaleTrFwd_bijective.{u}
  D_uElem_eq_of_isUnit := @FptCyclicHomotopy.D_uElem_eq_of_isUnit.{u}
  twistedDiff_comp_eq_zero := @FptCyclicHomotopy.twistedDiff_comp_eq_zero.{u}
  etaleTwistedFwd_bijective := @FptCyclicHomotopy.etaleTwistedFwd_bijective.{u}
  etaleTwistedFwd_comm := @FptCyclicHomotopy.etaleTwistedFwd_comm.{u}
