-- Prove2me | solution 1 for BipartiteQS.SchurWeyl.theorem_1_6
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T22:11:33.323918+00:00
-- url     : https://prove2.me/submissions/122bd497-def3-4f0a-8346-b655561bc322

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/


set_option autoImplicit false

namespace BipartiteQS.SchurWeyl
open scoped MonoidAlgebra Kronecker

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
variable {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

theorem intertwining_asAlgebraHom_apply (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (f : Representation.IntertwiningMap σ ρ) (a : MonoidAlgebra ℂ G) (v : W) :
    f.toLinearMap (σ.asAlgebraHom a v) = ρ.asAlgebraHom a (f.toLinearMap v) := by
  classical
  have h1 : ∀ g : G, f.toLinearMap (σ g v) = ρ g (f.toLinearMap v) := by
    intro g
    have h2 := LinearMap.congr_fun (f.isIntertwining' g) v
    simpa using h2
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
    exact h1 g
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a ha =>
    simp only [map_smul, LinearMap.smul_apply, ha]

theorem schur_scalar (σ : Representation ℂ G W) [σ.IsIrreducible] [FiniteDimensional ℂ W]
    (f : Representation.IntertwiningMap σ σ) : ∃ c : ℂ, f.toLinearMap = c • LinearMap.id := by
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := σ)).2 f
  refine ⟨c, ?_⟩
  have h : f = algebraMap ℂ _ c := hc.symm
  rw [h]
  have h2 : (algebraMap ℂ (Representation.IntertwiningMap σ σ) c).toLinearMap =
      c • (1 : Representation.IntertwiningMap σ σ).toLinearMap := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [h2]
  have h1lm : (1 : Representation.IntertwiningMap σ σ).toLinearMap = LinearMap.id := rfl
  rw [h1lm]

theorem asAlgebraHom_smul_id_of_central (σ : Representation ℂ G W) [σ.IsIrreducible]
    [FiniteDimensional ℂ W] (a : MonoidAlgebra ℂ G)
    (ha : ∀ b : MonoidAlgebra ℂ G, b * a = a * b) :
    ∃ c : ℂ, σ.asAlgebraHom a = c • LinearMap.id := by
  classical
  let f : Representation.IntertwiningMap σ σ :=
    { toLinearMap := σ.asAlgebraHom a
      isIntertwining' := by
        intro g
        have h := ha (MonoidAlgebra.of ℂ G g)
        have h2 := congrArg σ.asAlgebraHom h
        simp only [map_mul, Representation.asAlgebraHom_of] at h2
        ext v
        have h3 := LinearMap.congr_fun h2 v
        simpa [Module.End.mul_apply] using h3.symm }
  obtain ⟨c, hc⟩ := schur_scalar σ f
  exact ⟨c, hc⟩

noncomputable instance invertibleNatCardComplex : Invertible (Nat.card G : ℂ) :=
  ⟨(Nat.card G : ℂ)⁻¹, by simp, by simp⟩

theorem char_eq (σ : Representation ℂ G W) (g : G) :
    BipartiteQS.SchurWeyl.character σ g = Representation.character σ g := rfl

theorem charProjection_central (τ : Representation ℂ G U) [FiniteDimensional ℂ U] :
    ∀ b : MonoidAlgebra ℂ G, b * charProjection τ = charProjection τ * b := by
  classical
  intro b
  induction b using MonoidAlgebra.induction_on with
  | of g =>
    simp only [MonoidAlgebra.of_apply]
    unfold charProjection
    rw [Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ h : G, MonoidAlgebra.single g (1 : ℂ) * MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ h) =
        MonoidAlgebra.single (g * h)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ h) := by
      intro h
      rw [MonoidAlgebra.single_mul_single]; simp
    have hterm2 : ∀ h : G, MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ h) * MonoidAlgebra.single g (1 : ℂ) =
        MonoidAlgebra.single (h * g)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ h) := by
      intro h
      rw [MonoidAlgebra.single_mul_single]; simp
    rw [Finset.sum_congr rfl (fun h _ => hterm h), Finset.sum_congr rfl (fun h _ => hterm2 h)]
    have hre1 : (∑ h : G, MonoidAlgebra.single (g * h)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ h)) =
        ∑ h : G, MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ (g⁻¹ * h)) := by
      have hh := Equiv.sum_comp (Equiv.mulLeft g)
        (fun h => MonoidAlgebra.single h ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ (g⁻¹ * h)))
      rw [← hh]; apply Finset.sum_congr rfl; intro h _
      have hgg : g⁻¹ * (g * h) = h := by group
      simp [hgg]
    rw [hre1]
    have hre2 : (∑ h : G, MonoidAlgebra.single (h * g)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ h)) =
        ∑ h : G, MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ (h * g⁻¹)) := by
      have hh := Equiv.sum_comp (Equiv.mulRight g)
        (fun h => MonoidAlgebra.single h ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * character τ (h * g⁻¹)))
      rw [← hh]; apply Finset.sum_congr rfl; intro h _
      have hgg : (h * g) * g⁻¹ = h := by group
      simp [hgg]
    rw [hre2]
    apply Finset.sum_congr rfl; intro h _
    have hc1 : character τ (g⁻¹ * h) = character τ (h * g⁻¹) := by
      have hcm := Representation.char_mul_comm τ (g := h) (h := g⁻¹)
      exact hcm
    rw [hc1]
  | add a b ha hb => simp [add_mul, mul_add, ha, hb]
  | smul r a ha =>
    simp only [smul_mul_assoc, mul_smul_comm, ha]

theorem trace_asAlgebraHom_single (σ : Representation ℂ G W) [FiniteDimensional ℂ W]
    (g : G) (c : ℂ) :
    LinearMap.trace ℂ W (σ.asAlgebraHom (MonoidAlgebra.single g c)) = c * Representation.character σ g := by
  simp [Representation.asAlgebraHom_single, Representation.character]

noncomputable def charProjInv (τ : Representation ℂ G U) : MonoidAlgebra ℂ G :=
  ∑ g : G, MonoidAlgebra.single g
    ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ g⁻¹)

theorem charProjInv_central (τ : Representation ℂ G U) [FiniteDimensional ℂ U] :
    ∀ b : MonoidAlgebra ℂ G, b * charProjInv τ = charProjInv τ * b := by
  classical
  intro b
  induction b using MonoidAlgebra.induction_on with
  | of g =>
    simp only [MonoidAlgebra.of_apply]
    unfold charProjInv
    rw [Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ h : G, MonoidAlgebra.single g (1 : ℂ) * MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) =
        MonoidAlgebra.single (g * h)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) := by
      intro h
      rw [MonoidAlgebra.single_mul_single]; simp
    have hterm2 : ∀ h : G, MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) * MonoidAlgebra.single g (1 : ℂ) =
        MonoidAlgebra.single (h * g)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) := by
      intro h
      rw [MonoidAlgebra.single_mul_single]; simp
    rw [Finset.sum_congr rfl (fun h _ => hterm h), Finset.sum_congr rfl (fun h _ => hterm2 h)]
    have hre1 : (∑ h : G, MonoidAlgebra.single (g * h)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹)) =
        ∑ h : G, MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ (g⁻¹ * h)⁻¹) := by
      have hh := Equiv.sum_comp (Equiv.mulLeft g)
        (fun h => MonoidAlgebra.single h ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ (g⁻¹ * h)⁻¹))
      rw [← hh]; apply Finset.sum_congr rfl; intro h _
      have hgg : g⁻¹ * (g * h) = h := by group
      simp [hgg]
    rw [hre1]
    have hre2 : (∑ h : G, MonoidAlgebra.single (h * g)
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹)) =
        ∑ h : G, MonoidAlgebra.single h
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ (h * g⁻¹)⁻¹) := by
      have hh := Equiv.sum_comp (Equiv.mulRight g)
        (fun h => MonoidAlgebra.single h ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ (h * g⁻¹)⁻¹))
      rw [← hh]; apply Finset.sum_congr rfl; intro h _
      have hgg : (h * g) * g⁻¹ = h := by group
      simp [hgg]
    rw [hre2]
    apply Finset.sum_congr rfl; intro h _
    have hc1 : Representation.character τ (g⁻¹ * h)⁻¹ = Representation.character τ (h * g⁻¹)⁻¹ := by
      have hcm := Representation.char_mul_comm τ (g := h) (h := g⁻¹)
      have hinv : (g⁻¹ * h)⁻¹ = h⁻¹ * g := by group
      have hinv2 : (h * g⁻¹)⁻¹ = g * h⁻¹ := by group
      rw [hinv, hinv2]
      have hcm2 := Representation.char_mul_comm τ (g := h⁻¹) (h := g)
      exact hcm2.symm
    rw [hc1]
  | add a b ha hb => simp [add_mul, mul_add, ha, hb]
  | smul r a ha =>
    simp only [smul_mul_assoc, mul_smul_comm, ha]

theorem asAlgebraHom_charProjInv_scalar (σ : Representation ℂ G W) [σ.IsIrreducible]
    [FiniteDimensional ℂ W] (τ : Representation ℂ G U) [τ.IsIrreducible] [FiniteDimensional ℂ U] :
    ∃ c : ℂ, σ.asAlgebraHom (charProjInv τ) = c • LinearMap.id ∧
      (c ≠ 0 ↔ Nonempty (Representation.Equiv τ σ)) := by
  classical
  obtain ⟨c, hc⟩ := asAlgebraHom_smul_id_of_central σ (charProjInv τ) (charProjInv_central τ)
  refine ⟨c, hc, ?_⟩
  have hcard : (Nat.card G : ℂ) ≠ 0 := by
    have hpos : 0 < Nat.card G := Nat.card_pos
    exact_mod_cast ne_of_gt hpos
  have hcardF : (Fintype.card G : ℂ) = (Nat.card G : ℂ) := by rw [Nat.card_eq_fintype_card]
  have hdimW : (Module.finrank ℂ W : ℂ) ≠ 0 := by
    haveI : IsSimpleModule ℂ[G] σ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule σ).mp inferInstance
    have hnt : Nontrivial W := IsSimpleModule.nontrivial ℂ[G] σ.asModule
    have hpos : 0 < Module.finrank ℂ W := Module.finrank_pos
    exact_mod_cast ne_of_gt hpos
  have hdimU : (Module.finrank ℂ U : ℂ) ≠ 0 := by
    haveI : IsSimpleModule ℂ[G] τ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule τ).mp inferInstance
    have hnt : Nontrivial U := IsSimpleModule.nontrivial ℂ[G] τ.asModule
    have hpos : 0 < Module.finrank ℂ U := Module.finrank_pos
    exact_mod_cast ne_of_gt hpos
  have htrace : LinearMap.trace ℂ W (σ.asAlgebraHom (charProjInv τ)) =
      (Module.finrank ℂ W : ℂ) * c := by
    rw [hc]
    simp [LinearMap.trace_id, mul_comm]
  have htrace2 : LinearMap.trace ℂ W (σ.asAlgebraHom (charProjInv τ)) =
      (Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) *
        ∑ g : G, Representation.character σ g * Representation.character τ g⁻¹ := by
    unfold charProjInv
    rw [map_sum, map_sum]
    simp only [trace_asAlgebraHom_single]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring
  have horth : (Nat.card G : ℂ)⁻¹ * ∑ g : G, Representation.character σ g * Representation.character τ g⁻¹ =
      if Nonempty (Representation.Equiv τ σ) then (1 : ℂ) else 0 :=
    Representation.char_orthonormal σ τ
  have keyeq : (Module.finrank ℂ W : ℂ) * c =
      (Module.finrank ℂ U : ℂ) * (if Nonempty (Representation.Equiv τ σ) then (1 : ℂ) else 0) := by
    rw [← htrace, htrace2, hcardF]
    have hsum : ∑ g : G, Representation.character σ g * Representation.character τ g⁻¹ =
        (Nat.card G : ℂ) * (if Nonempty (Representation.Equiv τ σ) then (1 : ℂ) else 0) := by
      rw [← horth]
      field_simp
    rw [hsum]
    field_simp
  constructor
  · intro hc0
    by_contra hcon
    rw [if_neg hcon] at keyeq
    simp only [ne_eq, not_false_eq_true, mul_zero] at keyeq
    have h0 : (Module.finrank ℂ W : ℂ) * c = 0 := keyeq
    have hdisj := mul_eq_zero.mp h0
    rcases hdisj with h | h
    · exact hdimW h
    · exact hc0 h
  · intro hnon
    rw [if_pos hnon] at keyeq
    simp only [mul_one] at keyeq
    intro hc0
    rw [hc0, mul_zero] at keyeq
    exact hdimU keyeq.symm

theorem minimal_central_mul_eq_zero_or (p : MonoidAlgebra ℂ G) (hp : IsMinimalCentralProjection p)
    (q : MonoidAlgebra ℂ G) (hq_cent : ∀ a : MonoidAlgebra ℂ G, a * q = q * a) (hq_idem : q * q = q) :
    p * q = 0 ∨ p * q = p := by
  classical
  obtain ⟨⟨hpcent, hpidem⟩, hpne, hpmin⟩ := hp
  by_cases h0 : p * q = 0
  · exact Or.inl h0
  · right
    by_contra hne
    -- p = p*q + p*(1-q), both central idempotents, p*q≠0, p*(1-q)=p-p*q≠0
    apply hpmin
    refine ⟨p * q, p * (1 - q), ?_, ?_, h0, ?_, ?_⟩
    · constructor
      · intro a
        calc a * (p * q) = (a * p) * q := by rw [mul_assoc]
          _ = p * (a * q) := by rw [hpcent a, mul_assoc]
          _ = p * (a * q) := rfl
          _ = p * (q * a) := by rw [hq_cent a]
          _ = (p * q) * a := by simp [mul_assoc]
      · calc (p * q) * (p * q) = p * (q * p) * q := by simp [mul_assoc]
          _ = p * (p * q) * q := by rw [← hpcent q]
          _ = (p * p) * (q * q) := by simp [mul_assoc]
          _ = p * q := by rw [hpidem, hq_idem]
    · constructor
      · intro a
        calc a * (p * (1 - q)) = (a * p) * (1 - q) := by rw [mul_assoc]
          _ = (p * a) * (1 - q) := by rw [hpcent a]
          _ = p * (a * (1 - q)) := by rw [mul_assoc]
          _ = p * ((1 - q) * a) := by
              have h1 : a * (1 - q) = (1 - q) * a := by
                have hq1 : a * q = q * a := hq_cent a
                calc a * (1 - q) = a - a * q := by simp [mul_sub]
                  _ = a - q * a := by rw [hq1]
                  _ = (1 - q) * a := by simp [sub_mul]
              rw [h1]
          _ = (p * (1 - q)) * a := by simp [mul_assoc]
      · have hcomm : q * p = p * q := hpcent q
        calc (p * (1 - q)) * (p * (1 - q)) = p * ((1 - q) * p) * (1 - q) := by simp [mul_assoc]
          _ = p * (p * (1 - q)) * (1 - q) := by
              have h1 : (1 - q) * p = p * (1 - q) := by
                calc (1 - q) * p = p - q * p := by simp [sub_mul]
                  _ = p - p * q := by rw [hcomm]
                  _ = p * (1 - q) := by simp [mul_sub]
              rw [h1]
          _ = (p * p) * ((1 - q) * (1 - q)) := by simp [mul_assoc]
          _ = p * (1 - q) := by
              have h1qq : (1 - q) * (1 - q) = 1 - q := by
                calc (1 - q) * (1 - q) = 1 - q - q + q * q := by simp [sub_mul, mul_sub]; abel
                  _ = 1 - q := by rw [hq_idem]; simp
              rw [hpidem, h1qq]
    · intro h1
      apply hne
      have : p * (1 - q) = p - p * q := by simp [mul_sub]
      rw [h1] at this
      -- this : 0 = p - p*q → p = p*q
      have := sub_eq_zero.mp this.symm
      exact this.symm
    · have : p * q + p * (1 - q) = p := by simp [← mul_add]
      exact this.symm

theorem charProjInv_idem (τ : Representation ℂ G U) [τ.IsIrreducible] [FiniteDimensional ℂ U] :
    charProjInv τ * charProjInv τ = charProjInv τ := by
  classical
  have hdimU : (Module.finrank ℂ U : ℂ) ≠ 0 := by
    haveI : IsSimpleModule ℂ[G] τ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule τ).mp inferInstance
    have hnt : Nontrivial U := IsSimpleModule.nontrivial ℂ[G] τ.asModule
    have hpos : 0 < Module.finrank ℂ U := Module.finrank_pos
    exact_mod_cast ne_of_gt hpos
  have hcard : (Nat.card G : ℂ) ≠ 0 := by
    have hpos : 0 < Nat.card G := Nat.card_pos
    exact_mod_cast ne_of_gt hpos
  have hcardF : (Fintype.card G : ℂ) = (Nat.card G : ℂ) := by rw [Nat.card_eq_fintype_card]
  -- step 1: τ(charProjInv τ) = id, i.e. ∑_h χ(h⁻¹)τ(h) = (|G|/dτ) id as operators after scaling
  obtain ⟨c, hc, hciff⟩ := asAlgebraHom_charProjInv_scalar τ τ
  have hc1 : c = 1 := by
    have hnon : Nonempty (Representation.Equiv τ τ) := ⟨Representation.Equiv.refl τ⟩
    have hne := (hciff).mpr hnon
    -- trace: dτ * c = (dτ/|G|) ∑ χ(g)χ(g⁻¹) = dτ * 1 by orthonormality (σ=τ)
    have htrace : LinearMap.trace ℂ U (τ.asAlgebraHom (charProjInv τ)) =
        (Module.finrank ℂ U : ℂ) * c := by
      rw [hc]
      simp [LinearMap.trace_id, mul_comm]
    have htrace2 : LinearMap.trace ℂ U (τ.asAlgebraHom (charProjInv τ)) =
        (Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) *
          ∑ g : G, Representation.character τ g * Representation.character τ g⁻¹ := by
      unfold charProjInv
      rw [map_sum, map_sum]
      simp only [trace_asAlgebraHom_single]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring
    have horth := Representation.char_orthonormal τ τ
    rw [if_pos ⟨Representation.Equiv.refl τ⟩] at horth
    have hsum : ∑ g : G, Representation.character τ g * Representation.character τ g⁻¹ = (Nat.card G : ℂ) := by
      have hh : (Nat.card G : ℂ)⁻¹ * ∑ g : G, Representation.character τ g * Representation.character τ g⁻¹ = 1 := horth
      have hne : (Nat.card G : ℂ) ≠ 0 := hcard
      have h1 : (∑ g : G, Representation.character τ g * Representation.character τ g⁻¹) =
          (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ g : G, Representation.character τ g * Representation.character τ g⁻¹) := by
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rw [h1, hh, mul_one]
    rw [htrace2, hsum, hcardF] at htrace
    have hne : (Nat.card G : ℂ) ≠ 0 := hcard
    field_simp at htrace
    -- htrace should simplify to c = 1 or dτ*c=dτ
    have h2 : (Module.finrank ℂ U : ℂ) * c = (Module.finrank ℂ U : ℂ) := by
      have ht1 : c = 1 := htrace.symm
      rw [ht1, mul_one]
    have h3 : (Module.finrank ℂ U : ℂ) * (c - 1) = 0 := by
      rw [mul_sub, mul_one, h2, sub_self]
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hdimU
    · exact sub_eq_zero.mp h
  -- step 2: convolution identity for characters
  have hconv : ∀ x : G, ∑ h : G, Representation.character τ h⁻¹ * Representation.character τ (h * x) =
      (Nat.card G : ℂ) / (Module.finrank ℂ U : ℂ) * Representation.character τ x := by
    intro x
    have hop : ∑ h : G, ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) • τ h =
        LinearMap.id := by
      have h1 : τ.asAlgebraHom (charProjInv τ) = ∑ h : G, ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) • τ h := by
        unfold charProjInv
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro h _
        rw [Representation.asAlgebraHom_single]
      rw [hc1, one_smul] at hc
      rw [← hc, h1]
    have hopx : (∑ h : G, ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) • τ (h * x)) =
        τ x := by
      have h2 : ∀ h : G, τ (h * x) = τ h ∘ₗ τ x := by
        intro h
        rw [map_mul]
        rfl
      have h3 : (∑ h : G, ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) • τ h) ∘ₗ τ x = τ x := by
        rw [hop]
        simp
      rw [← h3]
      ext v
      simp only [LinearMap.sum_apply, LinearMap.comp_apply]
      apply Finset.sum_congr rfl
      intro h _
      rw [h2 h]
      simp [LinearMap.smul_comp, LinearMap.comp_apply]
    have htr : LinearMap.trace ℂ U (∑ h : G, ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) • τ (h * x)) =
        Representation.character τ x := by
      rw [hopx]
      rfl
    rw [map_sum] at htr
    have htermtr : ∀ h : G, LinearMap.trace ℂ U (((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) • τ (h * x)) =
        ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) * Representation.character τ (h * x) := by
      intro h
      rw [map_smul]
      simp [Representation.character, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun h _ => htermtr h)] at htr
    have hne1 : (Fintype.card G : ℂ) ≠ 0 := by rw [hcardF]; exact hcard
    have hne2 : (Module.finrank ℂ U : ℂ) ≠ 0 := hdimU
    have hsum2 : ∑ h : G, Representation.character τ h⁻¹ * Representation.character τ (h * x) =
        (Fintype.card G : ℂ) / (Module.finrank ℂ U : ℂ) * Representation.character τ x := by
      have h1 : (∑ h : G, ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ h⁻¹) * Representation.character τ (h * x)) =
          ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ)) * ∑ h : G, Representation.character τ h⁻¹ * Representation.character τ (h * x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        ring
      rw [h1] at htr
      field_simp at htr ⊢
      linear_combination htr
    rw [hcardF] at hsum2
    exact hsum2
  -- step 3: coeff computation
  apply MonoidAlgebra.ext
  -- goal is coeff finsupp equality; use Finsupp.ext pointwise below via `ext x`? MonoidAlgebra.ext reduces to coeff eq; then apply Finsupp.ext
  have hcoeffq : ∀ y : G, (charProjInv τ).coeff y =
      (Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ y⁻¹ := by
    intro y
    unfold charProjInv
    rw [MonoidAlgebra.coeff_sum]
    simp only [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single y]
    · simp
    · intro h _ hh
      rw [MonoidAlgebra.coeff_single]
      simp only [Finsupp.single_apply]
      rw [if_neg hh]
    · intro hmem
      exact absurd (Finset.mem_univ y) hmem
  ext x
  -- coeff of q*q at x: ∑_{g} coeff_g * coeff_{g⁻¹x}... use MonoidAlgebra.coeff_mul
  have hmul : (charProjInv τ * charProjInv τ).coeff x =
      ∑ g : G, (charProjInv τ).coeff g * (charProjInv τ).coeff (g⁻¹ * x) := by
    classical
    have hsum : ∀ (f : G →₀ ℂ) (F : G → ℂ → ℂ), (∀ g, F g (0:ℂ) = 0) → f.sum F = ∑ g : G, F g (f g) := by
      intro f F hF
      rw [Finsupp.sum]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro g _ hg
      have hg0 : f g = 0 := by simpa using hg
      rw [hg0, hF]
    rw [MonoidAlgebra.coeff_mul, hsum _ _ (by intro g; simp)]
    apply Finset.sum_congr rfl
    intro g _
    rw [hsum _ _ (by intro h; simp)]
    rw [Finset.sum_eq_single (g⁻¹ * x)]
    · rw [if_pos (by group : g * (g⁻¹ * x) = x)]
    · intro h _ hh
      rw [if_neg]
      intro hprod
      apply hh
      calc h = g⁻¹ * (g * h) := by group
        _ = g⁻¹ * x := by rw [hprod]
    · simp
  rw [hmul]
  rw [Finset.sum_congr rfl (fun g _ => by rw [hcoeffq g, hcoeffq (g⁻¹ * x)])]
  -- = ∑_g (d/|G|)² χ(g⁻¹) χ((g⁻¹x)⁻¹) = (d/|G|)² ∑_g χ(g⁻¹) χ(x⁻¹g)
  have hterm : ∀ g : G, (Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ g⁻¹ *
        ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ (g⁻¹ * x)⁻¹) =
      ((Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ)) ^ 2 * (Representation.character τ g⁻¹ * Representation.character τ (x⁻¹ * g)) := by
    intro g
    have hinv : (g⁻¹ * x)⁻¹ = x⁻¹ * g := by group
    rw [hinv]
    ring
  rw [Finset.sum_congr rfl (fun g _ => hterm g)]
  rw [← Finset.mul_sum]
  have hre : (∑ g : G, Representation.character τ g⁻¹ * Representation.character τ (x⁻¹ * g)) =
      ∑ g : G, Representation.character τ g⁻¹ * Representation.character τ (g * x⁻¹) := by
    apply Finset.sum_congr rfl
    intro g _
    congr 1
    have hcm := Representation.char_mul_comm τ (g := g) (h := x⁻¹)
    exact hcm
  rw [hre, hconv x⁻¹]
  rw [hcoeffq x]
  have hne1 : (Fintype.card G : ℂ) ≠ 0 := by rw [hcardF]; exact hcard
  have hne2 : (Module.finrank ℂ U : ℂ) ≠ 0 := hdimU
  have hcard' : (Nat.card G : ℂ) ≠ 0 := hcard
  field_simp
  rw [hcardF]

theorem smul_id_ne_zero {X : Type} [AddCommGroup X] [Module ℂ X] [Nontrivial X] {c : ℂ} (hc : c ≠ 0) :
    (c • LinearMap.id : X →ₗ[ℂ] X) ≠ 0 := by
  intro h0
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have h1 := LinearMap.congr_fun h0 v
  simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply] at h1
  rcases smul_eq_zero.mp h1 with h | h
  · exact hc h
  · exact hv h

theorem associated_unique {p : MonoidAlgebra ℂ G} (hp : IsMinimalCentralProjection p)
    {σ : Representation ℂ G W} [σ.IsIrreducible] [FiniteDimensional ℂ W] (hσp : σ.asAlgebraHom p ≠ 0)
    {τ : Representation ℂ G U} [τ.IsIrreducible] [FiniteDimensional ℂ U] (hτp : τ.asAlgebraHom p ≠ 0) :
    Nonempty (Representation.Equiv τ σ) := by
  classical
  obtain ⟨⟨hpcent, hpidem⟩, hpne, hpmin⟩ := hp
  obtain ⟨cσ, hcσ⟩ := asAlgebraHom_smul_id_of_central σ p hpcent
  have hcσne : cσ ≠ 0 := by
    intro h0
    apply hσp
    rw [hcσ, h0, zero_smul]
  obtain ⟨cτ, hcτ, hcτiff⟩ := asAlgebraHom_charProjInv_scalar σ τ
  obtain ⟨dτ, hdτ, hdτiff⟩ := asAlgebraHom_charProjInv_scalar τ τ
  haveI : Nontrivial W := by
    haveI : IsSimpleModule ℂ[G] σ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule σ).mp inferInstance
    exact IsSimpleModule.nontrivial ℂ[G] σ.asModule
  haveI : Nontrivial U := by
    haveI : IsSimpleModule ℂ[G] τ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule τ).mp inferInstance
    exact IsSimpleModule.nontrivial ℂ[G] τ.asModule
  have hdτne : dτ ≠ 0 := hdτiff.mpr ⟨Representation.Equiv.refl τ⟩
  have hτqne : τ.asAlgebraHom (charProjInv τ) ≠ 0 := by
    rw [hdτ]
    exact smul_id_ne_zero hdτne
  -- dichotomy for p * qτ
  have hdich := minimal_central_mul_eq_zero_or p ⟨⟨hpcent, hpidem⟩, hpne, hpmin⟩ (charProjInv τ)
    (charProjInv_central τ) (charProjInv_idem τ)
  have hpq_ne_zero : p * charProjInv τ ≠ 0 := by
    intro h0
    apply hτp
    have h1 : τ.asAlgebraHom (p * charProjInv τ) = 0 := by rw [h0]; simp
    rw [map_mul] at h1
    rw [hdτ] at h1
    -- τ(p) * (dτ • id) = dτ • τ(p) = 0, dτ≠0 ⇒ τ(p)=0 contradiction
    have h2 : dτ • τ.asAlgebraHom p = 0 := by
      have h3 : ∀ v : U, (τ.asAlgebraHom p) ((dτ • (LinearMap.id : U →ₗ[ℂ] U)) v) = dτ • (τ.asAlgebraHom p v) := by
        intro v
        simp
      have h4 : (τ.asAlgebraHom p) * (dτ • (LinearMap.id : U →ₗ[ℂ] U)) = dτ • τ.asAlgebraHom p := by
        ext v
        rw [Module.End.mul_apply, h3 v]
        rfl
      rw [← h4]
      exact h1
    exact (smul_eq_zero.mp h2).resolve_left hdτne
  have hpq : p * charProjInv τ = p := by
    rcases hdich with h | h
    · exact absurd h hpq_ne_zero
    · exact h
  -- σ(p) = σ(p*qτ) = σ(p)σ(qτ) = cσ • (cτ • id) = (cσ*cτ)•id; but σ(p)=cσ•id cσ≠0 ⇒ cτ≠0
  have hσq : σ.asAlgebraHom (charProjInv τ) ≠ 0 := by
    intro h0
    apply hσp
    have h1 : σ.asAlgebraHom (p * charProjInv τ) = σ.asAlgebraHom p := by rw [hpq]
    rw [map_mul, h0] at h1
    simp at h1
    exact h1.symm
  have hcτne : cτ ≠ 0 := by
    intro h0
    apply hσq
    rw [hcτ, h0, zero_smul]
  exact hcτiff.mp hcτne

theorem asAlgebraHom_p_eq_zero_of_not_equiv {p : MonoidAlgebra ℂ G} (hp : IsMinimalCentralProjection p)
    {σ : Representation ℂ G W} [σ.IsIrreducible] [FiniteDimensional ℂ W] (hσp : σ.asAlgebraHom p ≠ 0)
    {τ : Representation ℂ G U} [τ.IsIrreducible] [FiniteDimensional ℂ U]
    (hempty : IsEmpty (Representation.Equiv τ σ)) :
    τ.asAlgebraHom p = 0 := by
  classical
  by_contra hne
  have hnon := associated_unique hp hσp hne
  exact hempty.false hnon.some


theorem isotypic_eq_isotypicComponent (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [σ.IsIrreducible] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    isotypic ρ σ = (isotypicComponent ℂ[G] ρ.asModule σ.asModule).restrictScalars ℂ := by
  classical
  apply le_antisymm
  · intro x hx
    have key : ∀ y : V, y ∈ isotypic ρ σ → y ∈ (isotypicComponent ℂ[G] ρ.asModule σ.asModule).restrictScalars ℂ := by
      intro y hy
      unfold isotypic at hy
      refine Submodule.iSup_induction _ hy ?_ (motive := fun y => y ∈ (isotypicComponent ℂ[G] ρ.asModule σ.asModule).restrictScalars ℂ) ?_ ?_
      · intro f y hyf
        by_cases hf : f = 0
        · subst hf
          simp at hyf
          rw [hyf]
          exact Submodule.zero_mem _
        · haveI : IsSimpleModule ℂ[G] σ.asModule :=
            (Representation.irreducible_iff_isSimpleModule_asModule σ).mp inferInstance
          have hinj : Function.Injective f.toLinearMap := by
            have h := Representation.IsIrreducible.injective_or_eq_zero (ρ := σ) (σ := ρ) f
            rcases h with h | h
            · exact h
            · exfalso; apply hf; exact h
          set F : σ.asModule →ₗ[ℂ[G]] ρ.asModule :=
            Representation.IntertwiningMap.equivLinearMapAsModule σ ρ f with hFdef
          have hyF : y ∈ LinearMap.range F := hyf
          have hmem : (LinearMap.range F) ≤ isotypicComponent ℂ[G] ρ.asModule σ.asModule := by
            apply le_sSup
            exact ⟨(LinearEquiv.ofInjective F hinj).symm⟩
          exact hmem hyF
      · exact Submodule.zero_mem _
      · intro a b ha hb
        exact Submodule.add_mem _ ha hb
    exact key x hx
  · intro x hx
    have hstab : ∀ (g : G) (y : V), y ∈ isotypic ρ σ → ρ g y ∈ isotypic ρ σ := by
      intro g y hy
      have key : ∀ z : V, z ∈ isotypic ρ σ → ρ g z ∈ isotypic ρ σ := by
        intro z hz
        unfold isotypic at hz ⊢
        refine Submodule.iSup_induction _ hz ?_ (motive := fun z => ρ g z ∈ ⨆ f : Representation.IntertwiningMap σ ρ, LinearMap.range f.toLinearMap) ?_ ?_
        · intro f z hzf
          obtain ⟨w, hw⟩ := hzf
          rw [← hw]
          have h1 : ρ g (f.toLinearMap w) = f.toLinearMap (σ g w) := by
            have h2 := LinearMap.congr_fun (f.isIntertwining' g) w
            simpa using h2.symm
          rw [h1]
          exact Submodule.mem_iSup_of_mem f ⟨σ g w, rfl⟩
        · simp
        · intro a b ha hb
          rw [map_add]
          exact Submodule.add_mem _ ha hb
      exact key y hy
    set Ssub : Subrepresentation ρ := ⟨isotypic ρ σ, fun g {z} hz => hstab g z hz⟩ with hSdef
    set N : Submodule ℂ[G] ρ.asModule := Subrepresentation.subrepresentationSubmoduleOrderIso Ssub with hNdef
    have hv' : (x : ρ.asModule) ∈ isotypicComponent ℂ[G] ρ.asModule σ.asModule := hx
    unfold isotypicComponent at hv'
    have hv'' := (Submodule.mem_sSup (R := ℂ[G]) (M := ρ.asModule)).mp hv'
    have hxN : (x : ρ.asModule) ∈ N := by
      apply hv''
      intro m hm
      obtain ⟨e⟩ := hm
      set F : σ.asModule →ₗ[ℂ[G]] ρ.asModule := m.subtype ∘ₗ e.symm.toLinearMap with hFdef
      set f : Representation.IntertwiningMap σ ρ :=
        (Representation.IntertwiningMap.equivLinearMapAsModule σ ρ).symm F with hfdef
      intro z hz
      have hz2 : z = F (e ⟨z, hz⟩) := by
        rw [hFdef]
        simp
      have hmem : (z : V) ∈ isotypic ρ σ := by
        have h3 : (F (e ⟨z, hz⟩ : σ.asModule) : V) = f.toLinearMap (e ⟨z, hz⟩ : W) := rfl
        have hmem2 : f.toLinearMap (e ⟨z, hz⟩ : W) ∈ isotypic ρ σ :=
          Submodule.mem_iSup_of_mem f ⟨(e ⟨z, hz⟩ : W), rfl⟩
        rw [← h3, ← hz2] at hmem2
        exact hmem2
      exact hmem
    exact hxN


theorem subrepToRep_irreducible (ρ : Representation ℂ G V) (N : Submodule ℂ[G] ρ.asModule)
    [IsSimpleModule (MonoidAlgebra ℂ G) N] :
    (Subrepresentation.subrepresentationSubmoduleOrderIso.symm N).toRepresentation.IsIrreducible := by
  classical
  set Ssub : Subrepresentation ρ := Subrepresentation.subrepresentationSubmoduleOrderIso.symm N with hSdef
  set τN := Ssub.toRepresentation with hτdef
  have hact : ∀ (a : MonoidAlgebra ℂ G) (x : τN.asModule), ((τN.asAlgebraHom a x : τN.asModule) : V) = ρ.asAlgebraHom a (x.1 : V) := by
    intro a x
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
      rfl
    | add a b ha hb =>
      have h1 : ((τN.asAlgebraHom (a + b) x : τN.asModule) : V) =
          ((τN.asAlgebraHom a x : τN.asModule) : V) + ((τN.asAlgebraHom b x : τN.asModule) : V) := by
        rw [map_add]
        rfl
      rw [h1, ha, hb]
      simp
    | smul r a ha =>
      have h1 : ((τN.asAlgebraHom (r • a) x : τN.asModule) : V) =
          r • ((τN.asAlgebraHom a x : τN.asModule) : V) := by
        rw [map_smul]
        rfl
      rw [h1, ha]
      simp
  have hF : ∃ F : N →ₗ[ℂ[G]] τN.asModule, Function.Bijective F := by
    refine ⟨{ toFun := fun x => ⟨x.1, x.2⟩
              map_add' := fun x y => Subtype.ext rfl
              map_smul' := ?_ }, ?_⟩
    · intro a x
      have h1 := hact a (⟨x.1, x.2⟩ : τN.asModule)
      have h2 : ((a • x : N).1 : V) = ρ.asAlgebraHom a ((x.1 : ρ.asModule) : V) := rfl
      apply Subtype.ext
      show ((a • x : N).1 : V) = ((τN.asAlgebraHom a ⟨x.1, x.2⟩ : τN.asModule) : V)
      rw [h2]
      exact h1.symm
    · constructor
      · intro x y hxy
        exact Subtype.ext (congrArg Subtype.val hxy)
      · intro y
        exact ⟨⟨y.1, y.2⟩, Subtype.ext rfl⟩
  obtain ⟨F, hFbij⟩ := hF
  have hequiv : N ≃ₗ[ℂ[G]] τN.asModule := LinearEquiv.ofBijective F hFbij
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  exact IsSimpleModule.congr hequiv.symm

theorem subrepToRep_equiv_iff (ρ : Representation ℂ G V) (N : Submodule ℂ[G] ρ.asModule)
    (σ : Representation ℂ G W) :
    Nonempty (Representation.Equiv (Subrepresentation.subrepresentationSubmoduleOrderIso.symm N).toRepresentation σ) ↔
    Nonempty (N ≃ₗ[ℂ[G]] σ.asModule) := by
  classical
  set Ssub : Subrepresentation ρ := Subrepresentation.subrepresentationSubmoduleOrderIso.symm N with hSdef
  set τN := Ssub.toRepresentation with hτdef
  have hact : ∀ (a : MonoidAlgebra ℂ G) (x : τN.asModule), ((τN.asAlgebraHom a x : τN.asModule) : V) = ρ.asAlgebraHom a (x.1 : V) := by
    intro a x
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
      rfl
    | add a b ha hb =>
      have h1 : ((τN.asAlgebraHom (a + b) x : τN.asModule) : V) =
          ((τN.asAlgebraHom a x : τN.asModule) : V) + ((τN.asAlgebraHom b x : τN.asModule) : V) := by
        rw [map_add]
        rfl
      rw [h1, ha, hb]
      simp
    | smul r a ha =>
      have h1 : ((τN.asAlgebraHom (r • a) x : τN.asModule) : V) =
          r • ((τN.asAlgebraHom a x : τN.asModule) : V) := by
        rw [map_smul]
        rfl
      rw [h1, ha]
      simp
  have hF : ∃ F : N →ₗ[ℂ[G]] τN.asModule, Function.Bijective F := by
    refine ⟨{ toFun := fun x => ⟨x.1, x.2⟩
              map_add' := fun x y => Subtype.ext rfl
              map_smul' := ?_ }, ?_⟩
    · intro a x
      have h1 := hact a (⟨x.1, x.2⟩ : τN.asModule)
      have h2 : ((a • x : N).1 : V) = ρ.asAlgebraHom a ((x.1 : ρ.asModule) : V) := rfl
      apply Subtype.ext
      show ((a • x : N).1 : V) = ((τN.asAlgebraHom a ⟨x.1, x.2⟩ : τN.asModule) : V)
      rw [h2]
      exact h1.symm
    · constructor
      · intro x y hxy
        exact Subtype.ext (congrArg Subtype.val hxy)
      · intro y
        exact ⟨⟨y.1, y.2⟩, Subtype.ext rfl⟩
  obtain ⟨F, hFbij⟩ := hF
  have E : N ≃ₗ[ℂ[G]] τN.asModule := LinearEquiv.ofBijective F hFbij
  constructor
  · rintro ⟨e⟩
    set Ft : τN.asModule →ₗ[ℂ[G]] σ.asModule :=
      Representation.IntertwiningMap.equivLinearMapAsModule τN σ e.toIntertwiningMap with hFtdef
    have hFtbij : Function.Bijective Ft := by
      have h1 : Function.Bijective (e.toIntertwiningMap) := by
        constructor
        · intro x y hxy
          exact e.injective hxy
        · intro z
          obtain ⟨x, hx⟩ := e.toLinearEquiv.surjective z
          exact ⟨x, hx⟩
      exact h1
    exact ⟨E.trans (LinearEquiv.ofBijective Ft hFtbij)⟩
  · rintro ⟨eN⟩
    -- G : τN.asModule →ₗ[ℂ[G]] σ.asModule := Ft ∘ E.symm... E : N ≃ τN.asModule, eN : N ≃ σ.asModule. G := eN ∘ E.symm
    set Gmod : τN.asModule →ₗ[ℂ[G]] σ.asModule := eN.toLinearMap ∘ₗ E.symm.toLinearMap with hGdef
    set f : Representation.IntertwiningMap τN σ :=
      (Representation.IntertwiningMap.equivLinearMapAsModule τN σ).symm Gmod with hfdef
    have hfbij : Function.Bijective f := by
      have hGbij : Function.Bijective Gmod := (eN.bijective).comp (E.symm.bijective)
      have h1 : ∀ x, f x = Gmod x := fun x => rfl
      constructor
      · intro x y hxy
        apply hGbij.injective
        rw [← h1 x, ← h1 y]
        exact hxy
      · intro z
        obtain ⟨x, hx⟩ := hGbij.surjective z
        exact ⟨x, by rw [h1 x]; exact hx⟩
    exact ⟨f.ofBijective hfbij⟩


theorem subrepToRep_asModule_equiv (ρ : Representation ℂ G V) (N : Submodule ℂ[G] ρ.asModule) :
    Nonempty (N ≃ₗ[ℂ[G]] ((Subrepresentation.subrepresentationSubmoduleOrderIso.symm N).toRepresentation).asModule) := by
  classical
  set Ssub : Subrepresentation ρ := Subrepresentation.subrepresentationSubmoduleOrderIso.symm N with hSdef
  set τN := Ssub.toRepresentation with hτdef
  have hact : ∀ (a : MonoidAlgebra ℂ G) (x : τN.asModule), ((τN.asAlgebraHom a x : τN.asModule) : V) = ρ.asAlgebraHom a (x.1 : V) := by
    intro a x
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
      rfl
    | add a b ha hb =>
      have h1 : ((τN.asAlgebraHom (a + b) x : τN.asModule) : V) =
          ((τN.asAlgebraHom a x : τN.asModule) : V) + ((τN.asAlgebraHom b x : τN.asModule) : V) := by
        rw [map_add]
        rfl
      rw [h1, ha, hb]
      simp
    | smul r a ha =>
      have h1 : ((τN.asAlgebraHom (r • a) x : τN.asModule) : V) =
          r • ((τN.asAlgebraHom a x : τN.asModule) : V) := by
        rw [map_smul]
        rfl
      rw [h1, ha]
      simp
  have hF : ∃ F : N →ₗ[ℂ[G]] τN.asModule, Function.Bijective F := by
    refine ⟨{ toFun := fun x => ⟨x.1, x.2⟩
              map_add' := fun x y => Subtype.ext rfl
              map_smul' := ?_ }, ?_⟩
    · intro a x
      have h1 := hact a (⟨x.1, x.2⟩ : τN.asModule)
      have h2 : ((a • x : N).1 : V) = ρ.asAlgebraHom a ((x.1 : ρ.asModule) : V) := rfl
      apply Subtype.ext
      show ((a • x : N).1 : V) = ((τN.asAlgebraHom a ⟨x.1, x.2⟩ : τN.asModule) : V)
      rw [h2]
      exact h1.symm
    · constructor
      · intro x y hxy
        exact Subtype.ext (congrArg Subtype.val hxy)
      · intro y
        exact ⟨⟨y.1, y.2⟩, Subtype.ext rfl⟩
  obtain ⟨F, hFbij⟩ := hF
  exact ⟨LinearEquiv.ofBijective F hFbij⟩


theorem finrank_dual_eq (V' : Type) [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] :
    Module.finrank ℂ (Module.Dual ℂ V') = Module.finrank ℂ V' :=
  Subspace.dual_finrank_eq

theorem dual_isIrreducible (ρ : Representation ℂ G V) [ρ.IsIrreducible] [FiniteDimensional ℂ V] :
    ρ.dual.IsIrreducible := by
  classical
  have hntV : Nontrivial V := by
    have hirr : ρ.IsIrreducible := inferInstance
    rw [Representation.irreducible_iff_isSimpleModule_asModule] at hirr
    exact IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  haveI : Nontrivial (Module.Dual ℂ V) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
    exact ⟨φ, 0, fun h => hv (by have h2 := LinearMap.congr_fun h v; simp [hφ] at h2)⟩
  haveI : Nontrivial (Subrepresentation ρ.dual) := by
    refine ⟨⊤, ⊥, ?_⟩
    intro h
    have h2 := congrArg Subrepresentation.toSubmodule h
    change (⊤ : Submodule ℂ (Module.Dual ℂ V)) = ⊥ at h2
    obtain ⟨φ, hφ0⟩ := exists_ne (0 : Module.Dual ℂ V)
    have hmem : φ ∈ (⊥ : Submodule ℂ (Module.Dual ℂ V)) := by rw [← h2]; exact Submodule.mem_top
    simp at hmem
    exact hφ0 hmem
  refine { eq_bot_or_eq_top := fun W => ?_ }
  set Wsub : Submodule ℂ (Module.Dual ℂ V) := W.toSubmodule with hWdef
  have hWstab : ∀ (g : G) (f : Module.Dual ℂ V), f ∈ Wsub → ρ.dual g f ∈ Wsub := by
    intro g f hf
    exact W.apply_mem_toSubmodule g hf
  set A : Submodule ℂ V := Wsub.dualCoannihilator with hAdef
  have hAstab : ∀ (g : G) (v : V), v ∈ A → ρ g v ∈ A := by
    intro g v hv
    rw [hAdef, Submodule.mem_dualCoannihilator] at hv ⊢
    intro f hf
    have hf' : ρ.dual g⁻¹ f ∈ Wsub := hWstab g⁻¹ f hf
    have h3 := hv (ρ.dual g⁻¹ f) hf'
    simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply] at h3
    rw [inv_inv] at h3
    exact h3
  set Asub : Subrepresentation ρ := ⟨A, fun g {v} hv => hAstab g v hv⟩ with hAsdef
  by_cases hA0 : Asub = ⊥
  · right
    have hAeq : A = ⊥ := by
      have h := congrArg Subrepresentation.toSubmodule hA0
      exact h
    have hWtop : Wsub = ⊤ := by
      have hfr := Subspace.finrank_add_finrank_dualAnnihilator_eq (K := ℂ) (V := V) A
      have hdual : A.dualAnnihilator = Wsub := by
        rw [hAdef]
        exact Subspace.dualCoannihilator_dualAnnihilator_eq
      rw [hdual] at hfr
      have hAfr : Module.finrank ℂ A = 0 := by rw [hAeq]; simp
      rw [hAfr, zero_add] at hfr
      have hle : Module.finrank ℂ (⊤ : Submodule ℂ (Module.Dual ℂ V)) =
          Module.finrank ℂ (Module.Dual ℂ V) := by simp
      have heq : Module.finrank ℂ Wsub = Module.finrank ℂ (Module.Dual ℂ V) := by
        rw [Subspace.dual_finrank_eq]; exact hfr
      exact Submodule.eq_top_of_finrank_eq heq
    apply Subrepresentation.ext_iff.mpr
    show W.toSubmodule = (⊤ : Subrepresentation ρ.dual).toSubmodule
    rw [hWdef] at hWtop
    exact hWtop
  · left
    have hAtop : Asub = ⊤ := (eq_bot_or_eq_top Asub).resolve_left hA0
    have hAeq : A = ⊤ := by
      have h := congrArg Subrepresentation.toSubmodule hAtop
      exact h
    have hWbot : Wsub = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro f hf
      ext v
      have hv : v ∈ A := by rw [hAeq]; exact Submodule.mem_top
      rw [hAdef, Submodule.mem_dualCoannihilator] at hv
      simp [hv f hf]
    apply Subrepresentation.ext_iff.mpr
    show W.toSubmodule = (⊥ : Subrepresentation ρ.dual).toSubmodule
    rw [hWdef] at hWbot
    exact hWbot

theorem charProjection_eq_charProjInv_dual (τ : Representation ℂ G U) [FiniteDimensional ℂ U] :
    charProjection τ = charProjInv τ.dual := by
  classical
  apply MonoidAlgebra.ext
  ext g
  have hcoeff1 : (charProjection τ).coeff g =
      (Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ g := by
    unfold charProjection
    rw [MonoidAlgebra.coeff_sum]
    simp only [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single g]
    · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_true, char_eq]
    · intro h _ hh
      rw [MonoidAlgebra.coeff_single]
      simp only [Finsupp.single_apply]
      rw [if_neg hh]
    · intro hmem; exact absurd (Finset.mem_univ g) hmem
  have hcoeff2 : (charProjInv τ.dual).coeff g =
      (Module.finrank ℂ (Module.Dual ℂ U) : ℂ) / (Fintype.card G : ℂ) *
        Representation.character τ.dual g⁻¹ := by
    unfold charProjInv
    rw [MonoidAlgebra.coeff_sum]
    simp only [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single g]
    · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_true, char_eq]
    · intro h _ hh
      rw [MonoidAlgebra.coeff_single]
      simp only [Finsupp.single_apply]
      rw [if_neg hh]
    · intro hmem; exact absurd (Finset.mem_univ g) hmem
  rw [hcoeff1, hcoeff2, finrank_dual_eq]
  have hchar : Representation.character τ.dual g⁻¹ = Representation.character τ g := by
    rw [Representation.char_dual, inv_inv]
  rw [hchar]

theorem charProjInv_eq_charProjection_dual (τ : Representation ℂ G U) [FiniteDimensional ℂ U] :
    charProjInv τ = charProjection τ.dual := by
  classical
  apply MonoidAlgebra.ext
  ext g
  have hcoeff1 : (charProjInv τ).coeff g =
      (Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ) * Representation.character τ g⁻¹ := by
    unfold charProjInv
    rw [MonoidAlgebra.coeff_sum]
    simp only [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single g]
    · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_true, char_eq]
    · intro h _ hh
      rw [MonoidAlgebra.coeff_single]
      simp only [Finsupp.single_apply]
      rw [if_neg hh]
    · intro hmem; exact absurd (Finset.mem_univ g) hmem
  have hcoeff2 : (charProjection τ.dual).coeff g =
      (Module.finrank ℂ (Module.Dual ℂ U) : ℂ) / (Fintype.card G : ℂ) *
        Representation.character τ.dual g := by
    unfold charProjection
    rw [MonoidAlgebra.coeff_sum]
    simp only [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single g]
    · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_true, char_eq]
    · intro h _ hh
      rw [MonoidAlgebra.coeff_single]
      simp only [Finsupp.single_apply]
      rw [if_neg hh]
    · intro hmem; exact absurd (Finset.mem_univ g) hmem
  rw [hcoeff1, hcoeff2, finrank_dual_eq, Representation.char_dual]


/-! ## Determination, regular-module classification, minimal central projections -/

/-- The left-multiplication endomorphism of the regular module. -/
noncomputable def leftMulMap {a : MonoidAlgebra ℂ G}
    (ha : ∀ b : MonoidAlgebra ℂ G, b * a = a * b) :
    MonoidAlgebra ℂ G →ₗ[MonoidAlgebra ℂ G] MonoidAlgebra ℂ G where
  toFun := fun y => a * y
  map_add' := fun x y => by rw [mul_add]
  map_smul' := by
    intro r y
    show a * (r * y) = r * (a * y)
    rw [← mul_assoc, ← ha r, mul_assoc]

theorem leftMulMap_apply {a : MonoidAlgebra ℂ G}
    (ha : ∀ b : MonoidAlgebra ℂ G, b * a = a * b) (y : MonoidAlgebra ℂ G) :
    leftMulMap ha y = a * y := rfl

/-- The regular representation of `G` on the group algebra itself. -/
noncomputable def regRep : Representation ℂ G (MonoidAlgebra ℂ G) :=
  (MonoidAlgebra.lift ℂ (MonoidAlgebra ℂ G →ₗ[ℂ] MonoidAlgebra ℂ G) G).symm
    (Algebra.lmul ℂ (MonoidAlgebra ℂ G))

theorem regRep_asAlgebraHom_apply (a y : MonoidAlgebra ℂ G) :
    regRep.asAlgebraHom a y = a * y := by
  classical
  have hof : ∀ g : G, ∀ z : MonoidAlgebra ℂ G,
      regRep.asAlgebraHom ((MonoidAlgebra.of ℂ G) g) z =
        (MonoidAlgebra.of ℂ G g) * z := by
    intro g z
    rw [Representation.asAlgebraHom_of]
    show regRep g z = _
    simp [regRep]
  induction a using MonoidAlgebra.induction_on with
  | of g => exact hof g y
  | add a b ha hb =>
    rw [map_add]
    simp only [LinearMap.add_apply]
    rw [ha, hb, add_mul]
  | smul r a ha =>
    rw [map_smul]
    simp only [LinearMap.smul_apply]
    rw [ha, smul_mul_assoc]

/-- Every central element is detected by irreducible representations:
if `σ.asAlgebraHom x = 0` for every irreducible `σ`, then `x = 0`. -/
theorem eq_zero_of_forall_irred_apply_eq_zero {x : MonoidAlgebra ℂ G}
    (hxcent : ∀ b : MonoidAlgebra ℂ G, b * x = x * b)
    (h : ∀ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (σ : Representation ℂ G V), σ.IsIrreducible → σ.asAlgebraHom x = 0) :
    x = 0 := by
  classical
  have hsimple : ∀ N : Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G),
      IsSimpleModule (MonoidAlgebra ℂ G) N →
      ∀ y : MonoidAlgebra ℂ G, y ∈ N → x * y = 0 := by
    intro N hNsimple y hy
    haveI : IsSimpleModule (MonoidAlgebra ℂ G) N := hNsimple
    -- Use `ofModule'` on `↥N` itself (instances `Module ℂ ↥N` + `IsScalarTower ℂ ℂ[G] ↥N`
    -- are found by TC, `Submodule.isScalarTower'`), avoiding `RestrictScalars ℂ ℂ[G] ↥N`
    -- whose `Module ℂ` instance is deliberately non-canonical for a submodule carrier.
    -- Irreducibility: `asModule` of `ofModule'` is defeq to `↥N` with the `ℂ[G]`-action
    -- given by `asAlgebraHom`, which equals the original scalar action (formula below);
    -- transport along the identity `ℂ[G]`-linear equiv built from that formula.
    set τN : Representation ℂ G N := Representation.ofModule' (k := ℂ) (G := G) N with hτdef
    have hformula : ∀ (a : MonoidAlgebra ℂ G) (z : N), τN.asAlgebraHom a z = a • z := by
      intro a z
      induction a using MonoidAlgebra.induction_on with
      | of g => simp [hτdef, Representation.ofModule']
      | add a b ha hb => simp [map_add, LinearMap.add_apply, ha, hb, add_smul]
      | smul r a ha => simp [map_smul, LinearMap.smul_apply, ha, smul_mul_assoc]
    haveI : τN.IsIrreducible := by
      rw [Representation.irreducible_iff_isSimpleModule_asModule]
      have hequiv : N ≃ₗ[MonoidAlgebra ℂ G] τN.asModule :=
        { toFun := fun z => z
          map_add' := fun _ _ => rfl
          map_smul' := by
            intro a z
            have hz : (a • z : N) = τN.asAlgebraHom a z := (hformula a z).symm
            exact hz
          invFun := fun z => z
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact IsSimpleModule.congr hequiv.symm
    have hfin : FiniteDimensional ℂ N := by infer_instance
    have hzero := h N inferInstance inferInstance hfin τN inferInstance
    have h3 : x • (⟨y, hy⟩ : N) = 0 := by
      rw [← hformula x (⟨y, hy⟩ : N), hzero]
      simp
    have h4 : ((x • (⟨y, hy⟩ : N)).1 : MonoidAlgebra ℂ G) = x * y := rfl
    have h6 := congrArg Subtype.val h3
    rw [h4] at h6
    simpa using h6
  have hle : ∀ N ∈ {m : Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G) |
      IsSimpleModule (MonoidAlgebra ℂ G) m}, N ≤ LinearMap.ker (leftMulMap hxcent) := by
    intro N hN y hy
    have hNsimple : IsSimpleModule (MonoidAlgebra ℂ G) N := hN
    rw [LinearMap.mem_ker, leftMulMap_apply hxcent]
    exact hsimple N hNsimple y hy
  have hmem : (1 : MonoidAlgebra ℂ G) ∈ LinearMap.ker (leftMulMap hxcent) := by
    have htop := IsSemisimpleModule.sSup_simples_eq_top (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G)
    have hmem' : (1 : MonoidAlgebra ℂ G) ∈
        sSup {m : Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G) |
          IsSimpleModule (MonoidAlgebra ℂ G) m} := by
      rw [htop]
      exact Submodule.mem_top
    exact Submodule.mem_sSup.mp hmem' _ hle
  rw [LinearMap.mem_ker, leftMulMap_apply hxcent, mul_one] at hmem
  exact hmem

/-- Transport of an equivariance statement along `Representation.Equiv`. -/
theorem equiv_asAlgebraHom_ne_zero {σ : Representation ℂ G W} {τ : Representation ℂ G U}
    (e : Representation.Equiv τ σ) {p : MonoidAlgebra ℂ G} (hp : τ.asAlgebraHom p ≠ 0) :
    σ.asAlgebraHom p ≠ 0 := by
  classical
  intro h0
  apply hp
  have h1 : e.toIntertwiningMap.toLinearMap ∘ₗ τ.asAlgebraHom p =
      σ.asAlgebraHom p ∘ₗ e.toIntertwiningMap.toLinearMap :=
    LinearMap.ext fun v => intertwining_asAlgebraHom_apply σ τ e.toIntertwiningMap p v
  rw [h0, LinearMap.zero_comp] at h1
  have hinj : Function.Injective e.toIntertwiningMap.toLinearMap := e.injective
  ext v
  have hv := LinearMap.congr_fun h1 v
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hv
  have := hinj (a₁ := τ.asAlgebraHom p v) (a₂ := 0) (by rw [hv]; simp)
  simpa using this

theorem equiv_asAlgebraHom_eq_id {σ : Representation ℂ G W} {τ : Representation ℂ G U}
    (e : Representation.Equiv τ σ) {p : MonoidAlgebra ℂ G} (hp : τ.asAlgebraHom p = LinearMap.id) :
    σ.asAlgebraHom p = LinearMap.id := by
  classical
  ext v
  obtain ⟨w, hw⟩ := e.toLinearEquiv.surjective v
  have hew : e.toIntertwiningMap.toLinearMap w = v := hw
  have h1 : e.toIntertwiningMap.toLinearMap (τ.asAlgebraHom p w) =
      σ.asAlgebraHom p (e.toIntertwiningMap.toLinearMap w) :=
    intertwining_asAlgebraHom_apply σ τ e.toIntertwiningMap p w
  rw [hp] at h1
  simp only [LinearMap.id_apply] at h1
  rw [hew] at h1
  simp only [LinearMap.id_apply]
  exact h1.symm

theorem asAlgebraHom_charProjInv_self_eq_id (τ : Representation ℂ G U) [τ.IsIrreducible]
    [FiniteDimensional ℂ U] :
    τ.asAlgebraHom (charProjInv τ) = LinearMap.id := by
  classical
  obtain ⟨c, hc, hciff⟩ := asAlgebraHom_charProjInv_scalar τ τ
  have hcne : c ≠ 0 := hciff.mpr ⟨Representation.Equiv.refl τ⟩
  haveI : Nontrivial U := by
    haveI : IsSimpleModule ℂ[G] τ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule τ).mp inferInstance
    exact IsSimpleModule.nontrivial ℂ[G] τ.asModule
  have hcc : c * c = c := by
    have h1 : τ.asAlgebraHom (charProjInv τ * charProjInv τ) =
        τ.asAlgebraHom (charProjInv τ) := by rw [charProjInv_idem τ]
    rw [map_mul, hc] at h1
    have h2 : (c • LinearMap.id : U →ₗ[ℂ] U) * (c • LinearMap.id) = (c * c) • LinearMap.id := by
      ext v
      simp [Module.End.mul_apply, mul_smul]
    rw [h2] at h1
    by_contra hne
    obtain ⟨v, hv⟩ := exists_ne (0 : U)
    have h4 := LinearMap.congr_fun h1 v
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at h4
    have h5 : (c * c - c) • v = 0 := by
      rw [sub_smul, h4, sub_self]
    rcases smul_eq_zero.mp h5 with h | h
    · exact hne (eq_of_sub_eq_zero h)
    · exact hv h
  have hc1 : c = 1 := by
    have : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact sub_eq_zero.mpr hcc
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hcne
    · exact eq_of_sub_eq_zero h
  rw [hc, hc1, one_smul]

/-- `σ.asAlgebraHom (charProjInv τ) = id` when `σ ≃ τ`. -/
theorem asAlgebraHom_charProjInv_eq_id_of_equiv {σ : Representation ℂ G W} [σ.IsIrreducible]
    [FiniteDimensional ℂ W] {τ : Representation ℂ G U} [τ.IsIrreducible]
    [FiniteDimensional ℂ U] (e : Representation.Equiv τ σ) :
    σ.asAlgebraHom (charProjInv τ) = LinearMap.id :=
  equiv_asAlgebraHom_eq_id e (asAlgebraHom_charProjInv_self_eq_id τ)

/-- `charProjection τ` is idempotent, via `charProjection τ = charProjInv τ.dual`. -/
theorem charProjection_idem (τ : Representation ℂ G U) [τ.IsIrreducible] [FiniteDimensional ℂ U] :
    charProjection τ * charProjection τ = charProjection τ := by
  classical
  haveI := dual_isIrreducible τ
  rw [charProjection_eq_charProjInv_dual]
  haveI : FiniteDimensional ℂ (Module.Dual ℂ U) := by infer_instance
  exact charProjInv_idem τ.dual

/-- The scalar by which an irreducible representation acts on a central idempotent
is `0` or `1`. -/
theorem asAlgebraHom_central_idem_scalar (σ : Representation ℂ G W) [σ.IsIrreducible]
    [FiniteDimensional ℂ W] {a : MonoidAlgebra ℂ G}
    (ha : ∀ b : MonoidAlgebra ℂ G, b * a = a * b) (hidem : a * a = a) :
    ∃ c : ℂ, σ.asAlgebraHom a = c • LinearMap.id ∧ (c = 0 ∨ c = 1) := by
  classical
  obtain ⟨c, hc⟩ := asAlgebraHom_smul_id_of_central σ a ha
  refine ⟨c, hc, ?_⟩
  haveI : Nontrivial W := by
    haveI : IsSimpleModule ℂ[G] σ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule σ).mp inferInstance
    exact IsSimpleModule.nontrivial ℂ[G] σ.asModule
  have h1 : σ.asAlgebraHom (a * a) = σ.asAlgebraHom a := by rw [hidem]
  rw [map_mul, hc] at h1
  have h2 : (c • (LinearMap.id : W →ₗ[ℂ] W)) * (c • LinearMap.id) = (c * c) • LinearMap.id := by
    ext v; simp [Module.End.mul_apply, mul_smul]
  rw [h2] at h1
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have h4 := LinearMap.congr_fun h1 v
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at h4
  have h5 : (c * c - c) • v = 0 := by rw [sub_smul, h4, sub_self]
  rcases smul_eq_zero.mp h5 with h | h
  · have hcc : c * c = c := eq_of_sub_eq_zero h
    have : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact sub_eq_zero.mpr hcc
    rcases mul_eq_zero.mp this with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (eq_of_sub_eq_zero h1')
  · exact absurd h hv

theorem equiv_scalar_apply {σ : Representation ℂ G W} {τ : Representation ℂ G U}
    (e : Representation.Equiv τ σ) {a : MonoidAlgebra ℂ G} {c : ℂ}
    (hτa : τ.asAlgebraHom a = c • LinearMap.id) :
    σ.asAlgebraHom a = c • LinearMap.id := by
  classical
  ext v
  obtain ⟨w, hw⟩ := e.toLinearEquiv.surjective v
  have h1 : e.toIntertwiningMap.toLinearMap (τ.asAlgebraHom a w) =
      σ.asAlgebraHom a (e.toIntertwiningMap.toLinearMap w) :=
    intertwining_asAlgebraHom_apply σ τ e.toIntertwiningMap a w
  rw [hτa] at h1
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at h1
  have h2 : e.toIntertwiningMap.toLinearMap (c • w) = c • e.toIntertwiningMap.toLinearMap w :=
    e.toIntertwiningMap.toLinearMap.map_smul c w
  rw [h2] at h1
  have hew : e.toIntertwiningMap.toLinearMap w = v := hw
  rw [hew] at h1
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  exact h1.symm

/-- Key dichotomy: a central idempotent `q` with `q + r = charProjInv τ`
(`r` central idempotent) is `0` or `charProjInv τ`. -/
theorem eq_zero_or_eq_charProjInv_of_add {τ : Representation ℂ G U} [τ.IsIrreducible]
    [FiniteDimensional ℂ U] {q r : MonoidAlgebra ℂ G}
    (hqcent : ∀ b : MonoidAlgebra ℂ G, b * q = q * b) (hqidem : q * q = q)
    (hrcent : ∀ b : MonoidAlgebra ℂ G, b * r = r * b) (hridem : r * r = r)
    (hsum : q + r = charProjInv τ) :
    q = 0 ∨ q = charProjInv τ := by
  classical
  obtain ⟨cq, hcq, hcqr⟩ := asAlgebraHom_central_idem_scalar τ hqcent hqidem
  obtain ⟨cr, hcr, hcrr⟩ := asAlgebraHom_central_idem_scalar τ hrcent hridem
  -- ∀σ, σ(q - cq • charProjInv τ) = 0
  have hkill : ∀ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V') (_ : FiniteDimensional ℂ V')
      (σ : Representation ℂ G V'), σ.IsIrreducible →
      σ.asAlgebraHom (q - cq • charProjInv τ) = 0 := by
    intro V' _ _ _ σ hσirr
    haveI : σ.IsIrreducible := hσirr
    obtain ⟨cσ, hcσ, hcσciff⟩ := asAlgebraHom_charProjInv_scalar σ τ
    obtain ⟨d, hd, hdr⟩ := asAlgebraHom_central_idem_scalar σ hqcent hqidem
    obtain ⟨d', hd', hd'r⟩ := asAlgebraHom_central_idem_scalar σ hrcent hridem
    have hsumσ : (d + d') • (LinearMap.id : V' →ₗ[ℂ] V') = cσ • LinearMap.id := by
      have hh : σ.asAlgebraHom q + σ.asAlgebraHom r = σ.asAlgebraHom (charProjInv τ) := by
        rw [← map_add, hsum]
      rw [hd, hd', hcσ, ← add_smul] at hh
      exact hh
    have hnt : Nontrivial V' := by
      haveI : IsSimpleModule ℂ[G] σ.asModule :=
        (Representation.irreducible_iff_isSimpleModule_asModule σ).mp inferInstance
      exact IsSimpleModule.nontrivial ℂ[G] σ.asModule
    have hscalar : ∀ {a b : ℂ}, (a • (LinearMap.id : V' →ₗ[ℂ] V')) = b • LinearMap.id → a = b := by
      intro a b hab
      obtain ⟨v, hv⟩ := exists_ne (0 : V')
      have h1 := LinearMap.congr_fun hab v
      simp only [LinearMap.smul_apply, LinearMap.id_apply] at h1
      have h2 : (a - b) • v = 0 := by rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.mp h2 with h | h
      · exact eq_of_sub_eq_zero h
      · exact absurd h hv
    have hdd : d + d' = cσ := hscalar hsumσ
    by_cases heq : Nonempty (Representation.Equiv τ σ)
    · obtain ⟨e⟩ := heq
      -- σ(charProjInv τ) = id, so cσ = 1; σ(q) = cq • id by transport
      have hcσ1 : cσ = 1 := by
        have hid := asAlgebraHom_charProjInv_eq_id_of_equiv e
        rw [hcσ] at hid
        have : cσ • (LinearMap.id : V' →ₗ[ℂ] V') = (1 : ℂ) • LinearMap.id := by
          rw [one_smul]; exact hid
        exact hscalar this
      have hσq : σ.asAlgebraHom q = cq • LinearMap.id := equiv_scalar_apply e hcq
      rw [map_sub, map_smul, hσq, hcσ, hcσ1]
      simp
    · -- ¬equiv: cσ = 0, and d,d' ∈ {0,1} with d+d'=0 forces d=0
      haveI : IsEmpty (Representation.Equiv τ σ) := ⟨fun e => heq ⟨e⟩⟩
      have hcσ0 : cσ = 0 := by
        by_contra hne
        exact heq (hcσciff.mp hne)
      have hd0 : d = 0 := by
        rcases hdr with h | h
        · exact h
        · rcases hd'r with h' | h'
          · rw [h, h', hcσ0] at hdd; norm_num at hdd
          · rw [h, h', hcσ0] at hdd; norm_num at hdd
      rw [map_sub, map_smul, hd, hd0, hcσ, hcσ0]
      simp
  have hcent : ∀ b : MonoidAlgebra ℂ G, b * (q - cq • charProjInv τ) = (q - cq • charProjInv τ) * b := by
    intro b
    have h1 : b * q = q * b := hqcent b
    have h2 : b * charProjInv τ = charProjInv τ * b := charProjInv_central τ b
    simp [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h1, h2]
  have hzero : q - cq • charProjInv τ = 0 :=
    eq_zero_of_forall_irred_apply_eq_zero hcent hkill
  have hq_eq : q = cq • charProjInv τ := by
    have := sub_eq_zero.mp hzero
    exact this
  rcases hcqr with h | h
  · left
    rw [hq_eq, h, zero_smul]
  · right
    rw [hq_eq, h, one_smul]

theorem isMinimalCentralProjection_charProjInv (τ : Representation ℂ G U) [τ.IsIrreducible]
    [FiniteDimensional ℂ U] :
    IsMinimalCentralProjection (charProjInv τ) := by
  classical
  have hτnt : Nontrivial U := by
    haveI : IsSimpleModule ℂ[G] τ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule τ).mp inferInstance
    exact IsSimpleModule.nontrivial ℂ[G] τ.asModule
  refine ⟨⟨charProjInv_central τ, charProjInv_idem τ⟩, ?_, ?_⟩
  · intro h0
    have hid := asAlgebraHom_charProjInv_self_eq_id τ
    rw [h0] at hid
    obtain ⟨v, hv⟩ := exists_ne (0 : U)
    have h1 := LinearMap.congr_fun hid v
    simp at h1
    exact hv h1.symm
  · rintro ⟨q, r, ⟨hqcent, hqid⟩, ⟨hrcent, hrid⟩, hqne, hrne, hsum⟩
    rcases eq_zero_or_eq_charProjInv_of_add hqcent hqid hrcent hrid hsum.symm with h | h
    · exact hqne h
    · -- q = c, then r = c - q = 0
      apply hrne
      have hqr : q + r = charProjInv τ := hsum.symm
      have : r = charProjInv τ - q := by
        rw [← hqr]; exact (add_sub_cancel_left q r).symm
      rw [this, h, sub_self]

theorem isMinimalCentralProjection_charProjection (τ : Representation ℂ G U) [τ.IsIrreducible]
    [FiniteDimensional ℂ U] :
    IsMinimalCentralProjection (charProjection τ) := by
  classical
  haveI := dual_isIrreducible τ
  haveI : FiniteDimensional ℂ (Module.Dual ℂ U) := by infer_instance
  rw [charProjection_eq_charProjInv_dual]
  exact isMinimalCentralProjection_charProjInv τ.dual



/-- Action formula for a subrepresentation of the regular representation.
Here `z : S.toRepresentation` — note `S.toRepresentation` has carrier `↥S.toSubmodule`,
and `S.toRepresentation.asModule` is defeq to that carrier (same as in the
`subrepToRep_*` helpers, where the cast `(x : τN.asModule)` with `x.1` was used). -/
theorem subrepReg_asAlgebraHom_apply (S : Subrepresentation regRep) (a : MonoidAlgebra ℂ G)
    (z : S.toSubmodule) :
    ((S.toRepresentation.asAlgebraHom a z : S.toSubmodule) : MonoidAlgebra ℂ G) =
      a * (z.1 : MonoidAlgebra ℂ G) := by
  classical
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
    have h1 : ((S.toRepresentation g z : S.toSubmodule) : MonoidAlgebra ℂ G) =
        (regRep g (z.1 : MonoidAlgebra ℂ G)) := rfl
    rw [h1]
    have h2 : regRep g (z.1 : MonoidAlgebra ℂ G) =
        regRep.asAlgebraHom (MonoidAlgebra.of ℂ G g) (z.1 : MonoidAlgebra ℂ G) := by
      rw [Representation.asAlgebraHom_of]
    rw [h2, regRep_asAlgebraHom_apply]
    simp [MonoidAlgebra.of_apply]
  | add a b ha hb =>
    rw [map_add]
    have h1 : (((S.toRepresentation.asAlgebraHom a + S.toRepresentation.asAlgebraHom b) z :
        S.toSubmodule) : MonoidAlgebra ℂ G) =
        ((S.toRepresentation.asAlgebraHom a z : S.toSubmodule) : MonoidAlgebra ℂ G) +
          ((S.toRepresentation.asAlgebraHom b z : S.toSubmodule) : MonoidAlgebra ℂ G) := rfl
    rw [h1, ha, hb, add_mul]
  | smul r a ha =>
    rw [map_smul]
    have h1 : (((r • S.toRepresentation.asAlgebraHom a) z : S.toSubmodule) :
        MonoidAlgebra ℂ G) =
        r • ((S.toRepresentation.asAlgebraHom a z : S.toSubmodule) : MonoidAlgebra ℂ G) := rfl
    rw [h1, ha, smul_mul_assoc]

/-- Kernel of left multiplication by `a`, as a `ℂ`-submodule of the regular module. -/
noncomputable def leftMulKer (a : MonoidAlgebra ℂ G) : Submodule ℂ (MonoidAlgebra ℂ G) where
  carrier := {y : MonoidAlgebra ℂ G | a * y = 0}
  add_mem' := by
    intro y z hy hz
    show a * (y + z) = 0
    rw [mul_add, hy, hz, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro r y hy
    show a * (r • y) = 0
    rw [mul_smul_comm, hy, smul_zero]

theorem mem_leftMulKer {a : MonoidAlgebra ℂ G} {y : MonoidAlgebra ℂ G} :
    y ∈ leftMulKer a ↔ a * y = 0 := Iff.rfl

/-- Every nonzero `a` fails to annihilate some simple submodule of the regular module
(viewed with its own `ℂ[G]`-module structure, which is left multiplication). -/
theorem exists_simple_leftMul_ne_zero {a : MonoidAlgebra ℂ G} (ha : a ≠ 0) :
    ∃ N : Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G), IsSimpleModule (MonoidAlgebra ℂ G) N ∧
      ∃ z : N, a * (z.1 : MonoidAlgebra ℂ G) ≠ 0 := by
  classical
  have htop : sSup (isotypicComponents (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G)) = ⊤ :=
    sSup_isotypicComponents (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G)
  have h1notK : (1 : MonoidAlgebra ℂ G) ∉ leftMulKer a := by
    rw [mem_leftMulKer, mul_one]
    exact ha
  have hA : ∃ c ∈ isotypicComponents (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G),
      ∃ y : MonoidAlgebra ℂ G, y ∈ c ∧ a * y ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hle : (sSup (isotypicComponents (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G))).restrictScalars ℂ ≤
        leftMulKer a := by
      rw [Submodule.restrictScalars_sSup]
      apply sSup_le
      rintro _ ⟨c, hc, rfl⟩
      intro y hy
      rw [mem_leftMulKer]
      exact hcon c hc y hy
    have hmem : (1 : MonoidAlgebra ℂ G) ∈ leftMulKer a := by
      have h1 : (1 : MonoidAlgebra ℂ G) ∈
          (sSup (isotypicComponents (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G))).restrictScalars ℂ := by
        rw [htop]
        exact Submodule.mem_top
      exact hle h1
    exact h1notK hmem
  obtain ⟨c, hc, y, hy, hyne⟩ := hA
  obtain ⟨S, hSsimple, rfl⟩ := hc
  by_contra hcon
  push_neg at hcon
  apply hyne
  have hle : (isotypicComponent (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G) S).restrictScalars ℂ ≤
      leftMulKer a := by
    rw [isotypicComponent, Submodule.restrictScalars_sSup]
    apply sSup_le
    rintro _ ⟨m, ⟨e⟩, rfl⟩
    haveI : IsSimpleModule (MonoidAlgebra ℂ G) S := hSsimple
    haveI : IsSimpleModule (MonoidAlgebra ℂ G) m := IsSimpleModule.congr e
    intro z hz
    rw [mem_leftMulKer]
    exact hcon m inferInstance ⟨z, hz⟩
  have hymem : y ∈ leftMulKer a := hle hy
  rw [mem_leftMulKer] at hymem
  exact hymem

/-- Every nonzero element of the group algebra acts nontrivially in some irreducible
representation (obtained from a simple submodule of the regular module). -/
theorem exists_irred_associated_of_ne_zero {a : MonoidAlgebra ℂ G} (ha : a ≠ 0) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (σ : Representation ℂ G V), σ.IsIrreducible ∧ σ.asAlgebraHom a ≠ 0 := by
  classical
  obtain ⟨N, hNsimple, z, hz⟩ := exists_simple_leftMul_ne_zero ha
  -- `N` as a subrepresentation of `regRep`: its ℂ-submodule is `N.restrictScalars ℂ`,
  -- stable under `regRep g` since `regRep g y = (of g) * y` and `N` is a submodule.
  haveI : IsSimpleModule (MonoidAlgebra ℂ G) N := hNsimple
  set Ssub : Subrepresentation regRep :=
    { toSubmodule := N.restrictScalars ℂ
      apply_mem_toSubmodule := by
        intro g y hy
        show regRep g y ∈ N.restrictScalars ℂ
        have h1 : regRep g y = MonoidAlgebra.of ℂ G g * y := by
          rw [← regRep_asAlgebraHom_apply]
          simp [Representation.asAlgebraHom_of]
        rw [h1]
        exact N.smul_mem (MonoidAlgebra.of ℂ G g) hy } with hSdef
  refine ⟨Ssub.toSubmodule, inferInstance, inferInstance, ?_, Ssub.toRepresentation, ?_, ?_⟩
  · infer_instance
  · -- irreducibility via subrepToRep_irreducible with `N'` the submodule of `regRep.asModule`
    -- corresponding to `N`: `regRep.asModule` carrier is defeq to `MonoidAlgebra ℂ G`,
    -- and its `ℂ[G]`-action is left multiplication, same as `N`'s.
    have hN' : IsSimpleModule (MonoidAlgebra ℂ G)
        (Subrepresentation.subrepresentationSubmoduleOrderIso Ssub) := by
      have hequiv : (Subrepresentation.subrepresentationSubmoduleOrderIso Ssub) ≃ₗ[MonoidAlgebra ℂ G] N :=
        { toFun := fun w => ⟨w.1, w.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := by
            intro r w
            apply Subtype.ext
            show ((r • w : (Subrepresentation.subrepresentationSubmoduleOrderIso Ssub)).1 :
                MonoidAlgebra ℂ G) =
              ((r • (⟨w.1, w.2⟩ : N) : N).1 : MonoidAlgebra ℂ G)
            show ((r • w : (Subrepresentation.subrepresentationSubmoduleOrderIso Ssub)).1 :
                MonoidAlgebra ℂ G) =
              ((r • (⟨w.1, w.2⟩ : N) : N).1 : MonoidAlgebra ℂ G)
            have h1 : ((r • w : (Subrepresentation.subrepresentationSubmoduleOrderIso Ssub)).1 :
                MonoidAlgebra ℂ G) = regRep.asAlgebraHom r (w.1 : MonoidAlgebra ℂ G) := rfl
            rw [h1]
            exact regRep_asAlgebraHom_apply r (w.1 : MonoidAlgebra ℂ G)
          invFun := fun w => ⟨w.1, w.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      haveI : IsSimpleModule (MonoidAlgebra ℂ G) N := hNsimple
      exact IsSimpleModule.congr hequiv
    haveI := hN'
    have h2 := subrepToRep_irreducible regRep
      (Subrepresentation.subrepresentationSubmoduleOrderIso Ssub)
    -- `orderIso.symm (orderIso Ssub) = Ssub` definitionally (`left_inv` is `rfl`)
    exact h2
  · -- associated: σ(a) ≠ 0 because it sends `z` (viewed in Ssub) to `a * z.1 ≠ 0`
    intro h0
    apply hz
    have h1 := subrepReg_asAlgebraHom_apply Ssub a ⟨z.1, z.2⟩
    rw [h0] at h1
    simp at h1
    exact h1.symm


/-- Burnside surjectivity for an irreducible representation. -/
theorem asAlgebraHom_surjective (σ : Representation ℂ G V) [σ.IsIrreducible]
    [FiniteDimensional ℂ V] :
    Function.Surjective (σ.asAlgebraHom) := by
  classical
  haveI : IsSimpleModule ℂ[G] σ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule σ).mp inferInstance
  haveI : Module.Finite ℂ σ.asModule := Module.Finite.equiv σ.asModuleEquiv.symm
  haveI : Module.Finite (Module.End ℂ[G] σ.asModule) σ.asModule := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := σ.asModule)
    refine ⟨s, ?_⟩
    have hle : Submodule.span ℂ (s : Set σ.asModule) ≤
        (Submodule.span (Module.End ℂ[G] σ.asModule) (s : Set σ.asModule)).restrictScalars ℂ := by
      apply Submodule.span_le.mpr
      intro y hy
      exact Submodule.subset_span hy
    have htop : (Submodule.span (Module.End ℂ[G] σ.asModule) (s : Set σ.asModule)).restrictScalars ℂ = ⊤ :=
      top_unique (hs ▸ hle)
    apply Submodule.eq_top_iff'.mpr
    intro x
    have hx : x ∈ (Submodule.span (Module.End ℂ[G] σ.asModule) (s : Set σ.asModule)).restrictScalars ℂ := by
      rw [htop]; exact Submodule.mem_top
    exact hx
  have hsurj : Function.Surjective
      (Module.toModuleEnd (Module.End ℂ[G] σ.asModule) (S := ℂ[G]) σ.asModule) :=
    Module.Finite.toModuleEnd_moduleEnd_surjective
  have hSchur : Function.Bijective (algebraMap ℂ (Module.End ℂ[G] σ.asModule)) :=
    IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ
  intro T
  -- T transported to an `End ℂ[G]-asModule`-linear endomorphism of σ.asModule
  set T' : Module.End (Module.End ℂ[G] σ.asModule) σ.asModule :=
    { toFun := fun m => σ.asModuleEquiv.symm (T (σ.asModuleEquiv m))
      map_add' := by intro x y; simp [map_add]
      map_smul' := by
        intro e m
        obtain ⟨c, hc⟩ := hSchur.surjective e
        have hcm : ∀ m : σ.asModule, e • m = c • m := by
          intro m
          have h1 : e • m = (algebraMap ℂ (Module.End ℂ[G] σ.asModule) c) m := by
            rw [← hc]
            rfl
          rw [h1]
          simp [Algebra.algebraMap_eq_smul_one, Module.End.smul_def]
        simp only [RingHom.id_apply]
        rw [hcm m, map_smul, T.map_smul, hcm]
        simp [map_smul] } with hT'def
  obtain ⟨a, ha⟩ := hsurj T'
  refine ⟨a, ?_⟩
  ext v
  have hv : (Module.toModuleEnd (Module.End ℂ[G] σ.asModule) (S := ℂ[G]) σ.asModule a)
      (σ.asModuleEquiv.symm v) = T' (σ.asModuleEquiv.symm v) := by
    rw [ha]
  simp only [Module.toModuleEnd_apply] at hv
  -- LHS: a • (symm v) coerced to V equals σ.asAlgebraHom a v; RHS: T v
  have hL : ((a • σ.asModuleEquiv.symm v : σ.asModule) : V) = σ.asAlgebraHom a v := rfl
  have hR : (T' (σ.asModuleEquiv.symm v) : V) = T v := by
    show ((σ.asModuleEquiv.symm (T (σ.asModuleEquiv (σ.asModuleEquiv.symm v)))) : V) = T v
    have h1 : σ.asModuleEquiv (σ.asModuleEquiv.symm v) = v := σ.asModuleEquiv.apply_symm_apply v
    rw [h1]
    have h2 : ((σ.asModuleEquiv.symm (T v) : σ.asModule) : V) = T v := rfl
    exact h2
  rw [← hL, ← hR]
  exact hv


/-- Detection principle: an element annihilated by every irreducible representation
is zero. -/
theorem eq_zero_of_forall_irred_apply_eq_zero' {x : MonoidAlgebra ℂ G}
    (h : ∀ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (σ : Representation ℂ G V), σ.IsIrreducible → σ.asAlgebraHom x = 0) :
    x = 0 := by
  classical
  by_contra hx
  obtain ⟨V, hV1, hV2, hV3, σ, hσirr, hσne⟩ := exists_irred_associated_of_ne_zero hx
  exact hσne (h V hV1 hV2 hV3 σ hσirr)

/-- Transport along an equivalence, in the form: if `σ ≃ τ` then
`σ(a) = e ∘ τ(a) ∘ e⁻¹` (as linear maps, via the intertwining map). -/
theorem equiv_asAlgebraHom_conj {σ : Representation ℂ G W} {τ : Representation ℂ G U}
    (e : Representation.Equiv τ σ) (a : MonoidAlgebra ℂ G) :
    ∀ v, e.toIntertwiningMap.toLinearMap (τ.asAlgebraHom a
      (e.toLinearEquiv.symm v)) = σ.asAlgebraHom a v := by
  intro v
  have h1 := intertwining_asAlgebraHom_apply σ τ e.toIntertwiningMap a (e.toLinearEquiv.symm v)
  have h2 : e.toIntertwiningMap.toLinearMap (e.toLinearEquiv.symm v) = v := by
    have h3 : e.toIntertwiningMap.toLinearMap = e.toLinearEquiv.toLinearMap := rfl
    rw [h3]
    exact e.toLinearEquiv.apply_symm_apply v
  rw [h2] at h1
  exact h1

theorem finrank_range_le_one_of_minimal {p : MonoidAlgebra ℂ G}
    (hp : IsMinimalProjection p) (σ : Representation ℂ G V) [σ.IsIrreducible]
    [FiniteDimensional ℂ V] (hσp : σ.asAlgebraHom p ≠ 0) :
    Module.finrank ℂ (LinearMap.range (σ.asAlgebraHom p)) ≤ 1 := by
  classical
  obtain ⟨hpidem, hpne, hpmin⟩ := hp
  have hIdem : IsIdempotentElem (σ.asAlgebraHom p) := by
    show (σ.asAlgebraHom p) * (σ.asAlgebraHom p) = σ.asAlgebraHom p
    rw [← map_mul, hpidem]
  set P := σ.asAlgebraHom p with hPdef
  set R := LinearMap.range P with hRdef
  have hRdim : 0 < Module.finrank ℂ R := by
    have h1 : R ≠ ⊥ := by
      rw [hRdef, Ne, LinearMap.range_eq_bot]
      exact hσp
    have h2 : Nontrivial R := Submodule.nontrivial_iff_ne_bot.mpr h1
    exact Module.finrank_pos
  by_contra hgt
  push_neg at hgt
  have hdim2 : 2 ≤ Module.finrank ℂ R := hgt
  -- e ∈ R nonzero
  obtain ⟨e, heR, he0⟩ : ∃ e : V, e ∈ R ∧ e ≠ 0 := by
    have hRbot : R ≠ ⊥ := by
      intro hbot
      rw [hbot] at hdim2
      simp at hdim2
    obtain ⟨e, heR, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hRbot
    exact ⟨e, heR, he0⟩
  have hPe : P e = e := by
    obtain ⟨v, hv⟩ := heR
    rw [← hv]
    have h1 := LinearMap.congr_fun hIdem.eq v
    simp only [Module.End.mul_apply] at h1
    exact h1
  -- Functional ψ on R with ψ(e)=1 (exists_dual), extend to V by ψ∘P:
  -- E := e ⊗ (ψ∘P) i.e. `fun v => ψ (P v) • e` as a linear map V → V.
  have hRnt : Nontrivial R :=
    ⟨⟨e, heR⟩, 0, fun h => he0 (by
      have h2 := congrArg Subtype.val h
      simpa using h2)⟩
  obtain ⟨ψ0, hψ0⟩ := Module.Projective.exists_dual_eq_one ℂ (show (⟨e, heR⟩ : R) ≠ 0 from by
    intro h
    apply he0
    have := congrArg Subtype.val h
    simpa using this)
  -- ψ : V →ₗ[ℂ] ℂ, ψ(v) = ψ0 ⟨P v, mem_range_self⟩
  set ψ : V →ₗ[ℂ] ℂ := ψ0 ∘ₗ (P.codRestrict R (fun v => LinearMap.mem_range_self P v)) with hψdef
  have hψe : ψ e = 1 := by
    have h1 : (P.codRestrict R (fun v => LinearMap.mem_range_self P v)) e = ⟨e, heR⟩ := by
      apply Subtype.ext
      show P e = e
      exact hPe
    rw [hψdef]
    simp [LinearMap.comp_apply, h1, hψ0]
  have hψker : ∀ v, P v = 0 → ψ v = 0 := by
    intro v hv
    show ψ0 _ = 0
    have : (P.codRestrict R (fun v => LinearMap.mem_range_self P v)) v = 0 := by
      apply Subtype.ext
      show P v = 0
      exact hv
    rw [this]
    simp
  -- E := rank-one map v ↦ ψ v • e
  set E : V →ₗ[ℂ] V := (LinearMap.smulRight ψ e) with hEdef
  have hEv : ∀ v, E v = ψ v • e := fun v => rfl
  have hEE : ∀ v, E (E v) = E v := by
    intro v
    rw [hEv, hEv]
    have hψe' : ψ (ψ v • e) = ψ v := by
      rw [map_smul, hψe, smul_eq_mul, mul_one]
    rw [hψe']
  have hEne : E ≠ 0 := by
    intro h0
    have h1 : E e = 0 := by rw [h0]; simp
    rw [hEv, hψe, one_smul] at h1
    exact he0 h1
  have hEP : ∀ v, E (P v) = E v := by
    intro v
    rw [hEv, hEv]
    congr 1
    have hψPv : ψ (P v) = ψ v := by
      have h1 : P (P v) = P v := by
        have := LinearMap.congr_fun hIdem.eq v
        simpa [Module.End.mul_apply] using this
      -- ψ(Pv) uses P(Pv)=Pv... ψ def: ψ0⟨P(Pv)⟩ vs ψ0⟨Pv⟩ equal since P(Pv)=Pv
      show ψ0 _ = ψ0 _
      congr 1
      apply Subtype.ext
      exact h1
    exact hψPv
  have hPE : ∀ v, P (E v) = E v := by
    intro v
    rw [hEv, map_smul, hPe]
  -- Lift E to A via Burnside, cut by p and charProjInv σ
  obtain ⟨b, hb⟩ := asAlgebraHom_surjective σ E
  set cσ := charProjInv σ with hcσdef
  set q : MonoidAlgebra ℂ G := p * cσ * b * p with hqdef
  -- σ(q) = E
  have hσq : σ.asAlgebraHom q = E := by
    rw [hqdef, map_mul, map_mul, map_mul, hcσdef, asAlgebraHom_charProjInv_self_eq_id σ, hb]
    -- σ(p) * id * E * σ(p) = P E P = E (by hEP/hPE as endomorphisms)
    ext v
    simp only [Module.End.mul_apply, LinearMap.id_apply]
    rw [hEP, hPE]
  -- q is idempotent: check at every irreducible
  have hqid : q * q = q := by
    rw [← sub_eq_zero]
    apply eq_zero_of_forall_irred_apply_eq_zero'
    intro V' _ _ _ σ' hσ'irr
    haveI : σ'.IsIrreducible := hσ'irr
    by_cases heq : Nonempty (Representation.Equiv σ σ')
    · obtain ⟨e⟩ := heq
      -- σ'(q*q-q) transported from σ: σ(q*q-q)=0
      have hσqq : σ.asAlgebraHom (q * q - q) = 0 := by
        rw [map_sub, map_mul, hσq]
        ext v
        simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.zero_apply]
        rw [hEE, sub_self]
      have h1 : σ'.asAlgebraHom (q * q - q) =
          (e.toIntertwiningMap.toLinearMap ∘ₗ σ.asAlgebraHom (q * q - q) ∘ₗ
            e.toLinearEquiv.symm.toLinearMap) := by
        ext v
        have h2 := equiv_asAlgebraHom_conj e (q * q - q) v
        simp only [LinearMap.comp_apply] at *
        rw [← h2]
        rfl
      rw [h1, hσqq]
      simp
    · -- σ' not equiv σ: σ'(cσ) = 0 so σ'(q) = 0
      haveI : IsEmpty (Representation.Equiv σ σ') := ⟨fun e => heq ⟨e⟩⟩
      obtain ⟨cc, hcc, hcciff⟩ := asAlgebraHom_charProjInv_scalar σ' σ
      have hcc0 : cc = 0 := by
        by_contra hne
        exact heq (hcciff.mp hne)
      have hσ'q : σ'.asAlgebraHom q = 0 := by
        rw [hqdef, map_mul, map_mul, map_mul, hcσdef, hcc, hcc0]
        simp
      rw [map_sub, map_mul, hσ'q]
      simp
  -- p - q is idempotent, nonzero; q nonzero; p = q + (p-q) contradicts minimality
  have hpq_idem : (p - q) * (p - q) = p - q := by
    have hpp : p * p = p := hpidem
    have hcomm : p * q = q := by
      rw [hqdef]
      calc p * (p * cσ * b * p) = (p * p) * (cσ * b * p) := by simp [mul_assoc]
        _ = p * (cσ * b * p) := by rw [hpp]
        _ = p * cσ * b * p := by simp [mul_assoc]
    have hqcomm : q * p = q := by
      rw [hqdef]
      simp [mul_assoc, hpp]
    -- (p-q)² = p² - pq - qp + q² = p - q - q + q
    have h1 : (p - q) * (p - q) = p * p - p * q - q * p + q * q := by
      simp [mul_sub, sub_mul]; abel
    rw [h1, hpp, hcomm, hqcomm, hqid]
    abel
  have hqne : q ≠ 0 := by
    intro h0
    rw [h0] at hσq
    simp at hσq
    exact hEne hσq.symm
  have hpqne : p - q ≠ 0 := by
    intro h0
    -- σ(p-q) = P - E ≠ 0: apply at some f ∈ R with f ∉ ℂe (dim R ≥ 2)
    have hσpq : σ.asAlgebraHom (p - q) = P - E := by
      rw [map_sub, hσq]
    rw [h0] at hσpq
    simp at hσpq
    -- P - E = 0 implies every r ∈ R is in ℂe? E(p) = P(p) for r=Pv: ψ(v)•e = Pv; range P ⊆ ℂe
    have hsub : R ≤ Submodule.span ℂ {e} := by
      intro x hx
      obtain ⟨v, hv⟩ := hx
      have h1 : P v = E v := by
        have h2 := LinearMap.congr_fun hσpq v
        simp only [LinearMap.sub_apply, LinearMap.zero_apply] at h2
        exact eq_of_sub_eq_zero h2.symm
      rw [← hv, h1, hEv]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
    have hfin : Module.finrank ℂ R ≤ 1 := by
      have h1 : Module.finrank ℂ (Submodule.span ℂ {e}) = 1 := by
        rw [finrank_span_singleton (by exact_mod_cast he0)]
      have h2 : Module.finrank ℂ R ≤ Module.finrank ℂ (Submodule.span ℂ {e}) := Submodule.finrank_mono hsub
      omega
    omega
  apply hpmin
  exact ⟨q, p - q, hqid, hpq_idem, hqne, hpqne, by simp [add_sub_cancel]⟩

/-- For a minimal projection `p` and irreducible `σ` with `σ(p) ≠ 0`,
`σ(p a p)` is a scalar multiple of `σ(p)`. -/
theorem exists_scalar_asAlgebraHom_pap {p : MonoidAlgebra ℂ G} (hp : IsMinimalProjection p)
    (σ : Representation ℂ G V) [σ.IsIrreducible] [FiniteDimensional ℂ V]
    (hσp : σ.asAlgebraHom p ≠ 0) (a : MonoidAlgebra ℂ G) :
    ∃ c : ℂ, σ.asAlgebraHom (p * a * p) = c • σ.asAlgebraHom p := by
  classical
  obtain ⟨hpidem, hpne, hpmin⟩ := hp
  have hle1 := finrank_range_le_one_of_minimal ⟨hpidem, hpne, hpmin⟩ σ hσp
  have hge1 : 0 < Module.finrank ℂ (LinearMap.range (σ.asAlgebraHom p)) := by
    have h1 : LinearMap.range (σ.asAlgebraHom p) ≠ ⊥ := by
      rw [Ne, LinearMap.range_eq_bot]
      exact hσp
    have h2 : Nontrivial (LinearMap.range (σ.asAlgebraHom p)) :=
      Submodule.nontrivial_iff_ne_bot.mpr h1
    exact Module.finrank_pos
  have hfin1 : Module.finrank ℂ (LinearMap.range (σ.asAlgebraHom p)) = 1 := by omega
  have hIdem : IsIdempotentElem (σ.asAlgebraHom p) := by
    show (σ.asAlgebraHom p) * (σ.asAlgebraHom p) = σ.asAlgebraHom p
    rw [← map_mul, hpidem]
  have htrP : LinearMap.trace ℂ V (σ.asAlgebraHom p) = 1 := by
    have h1 := (LinearMap.IsIdempotentElem.isProj_range _ hIdem).trace
    rw [hfin1] at h1
    simpa using h1
  obtain ⟨e, heR, he0⟩ : ∃ e : V, e ∈ LinearMap.range (σ.asAlgebraHom p) ∧ e ≠ 0 := by
    have hRbot : LinearMap.range (σ.asAlgebraHom p) ≠ ⊥ := by
      rw [Ne, LinearMap.range_eq_bot]
      exact hσp
    obtain ⟨e, heR, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hRbot
    exact ⟨e, heR, he0⟩
  have hPe : σ.asAlgebraHom p e = e := by
    obtain ⟨v, hv⟩ := heR
    rw [← hv]
    have h1 : (σ.asAlgebraHom p) * (σ.asAlgebraHom p) = σ.asAlgebraHom p := by
      rw [← map_mul, hpidem]
    have h2 := LinearMap.congr_fun h1 v
    simpa [Module.End.mul_apply] using h2
  have hspan : LinearMap.range (σ.asAlgebraHom p) = Submodule.span ℂ {e} := by
    have hle : Submodule.span ℂ {e} ≤ LinearMap.range (σ.asAlgebraHom p) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heR)
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton he0, hfin1])).symm
  -- every vector of range is a scalar multiple of e; P is determined by e
  -- Let c₀ := the scalar with σ(a) e ∈ ... : P (σ(a) e) = c₀ • e since P(σ(a)e) ∈ range P.
  -- σ(p a p) v = P (σ(a) (P v)); P v = ψ(v) • e for ψ from... use: Pv ∈ span e so Pv = (coeff) • e.
  -- Define c via: σ(a) e = α • e + w with w ∈ ker P? Simpler: P(σ(a)e) ∈ span{e}, so = c • e.
  have hmem : σ.asAlgebraHom p (σ.asAlgebraHom a e) ∈ Submodule.span ℂ {e} := by
    rw [← hspan]
    exact LinearMap.mem_range_self _ _
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  ext v
  have hPv : σ.asAlgebraHom p v ∈ Submodule.span ℂ {e} := by
    rw [← hspan]
    exact LinearMap.mem_range_self _ _
  rw [Submodule.mem_span_singleton] at hPv
  obtain ⟨d, hd⟩ := hPv
  have hL : σ.asAlgebraHom (p * a * p) v = σ.asAlgebraHom p (σ.asAlgebraHom a (σ.asAlgebraHom p v)) := by
    rw [map_mul, map_mul]
    rfl
  rw [hL, ← hd, map_smul, map_smul, ← hc]
  show d • (c • e) = (c • σ.asAlgebraHom p) v
  simp only [LinearMap.smul_apply]
  rw [← hd, smul_smul, smul_smul, mul_comm]

/-- For a minimal projection `p` with associated irreducible `σ₀`, `p` is supported
on the `σ₀`-block: `p * charProjInv σ₀ = p`. -/
theorem minimalProj_mul_charProjInv {p : MonoidAlgebra ℂ G} (hp : IsMinimalProjection p)
    {V₀ : Type} [AddCommGroup V₀] [Module ℂ V₀] [FiniteDimensional ℂ V₀]
    (σ₀ : Representation ℂ G V₀) [σ₀.IsIrreducible] (hσ₀p : σ₀.asAlgebraHom p ≠ 0) :
    p * charProjInv σ₀ = p := by
  classical
  obtain ⟨hpidem, hpne, hpmin⟩ := hp
  set cc := charProjInv σ₀ with hccdef
  have hcccent : ∀ b : MonoidAlgebra ℂ G, b * cc = cc * b := charProjInv_central σ₀
  have hccidem : cc * cc = cc := charProjInv_idem σ₀
  have h1cc : (1 - cc) * (1 - cc) = 1 - cc := by
    have h1 : (1 - cc) * (1 - cc) = 1 - cc - cc + cc * cc := by simp [mul_sub, sub_mul]; abel
    rw [h1, hccidem]; simp
  have hpc_idem : (p * cc) * (p * cc) = p * cc := by
    have h1 : (p * cc) * (p * cc) = (p * p) * (cc * cc) := by
      calc (p * cc) * (p * cc) = p * (cc * p) * cc := by simp [mul_assoc]
        _ = p * (p * cc) * cc := by rw [hcccent p]
        _ = (p * p) * (cc * cc) := by simp [mul_assoc]
    rw [h1, hpidem, hccidem]
  have hp1c_idem : (p * (1 - cc)) * (p * (1 - cc)) = p * (1 - cc) := by
    have hcent1 : (1 - cc) * p = p * (1 - cc) := by
      have h2 : cc * p = p * cc := (hcccent p).symm
      calc (1 - cc) * p = p - cc * p := by simp [sub_mul]
        _ = p - p * cc := by rw [h2]
        _ = p * (1 - cc) := by simp [mul_sub]
    have h1 : (p * (1 - cc)) * (p * (1 - cc)) = (p * p) * ((1 - cc) * (1 - cc)) := by
      calc (p * (1 - cc)) * (p * (1 - cc)) = p * ((1 - cc) * p) * (1 - cc) := by simp [mul_assoc]
        _ = p * (p * (1 - cc)) * (1 - cc) := by rw [hcent1]
        _ = (p * p) * ((1 - cc) * (1 - cc)) := by simp [mul_assoc]
    rw [h1, hpidem, h1cc]
  have hdecomp : p = p * cc + p * (1 - cc) := by simp [← mul_add]
  have hpcne : p * cc ≠ 0 := by
    intro h0
    apply hσ₀p
    have h1 : σ₀.asAlgebraHom (p * cc) = 0 := by rw [h0]; simp
    rw [map_mul, show σ₀.asAlgebraHom cc = LinearMap.id from asAlgebraHom_charProjInv_self_eq_id σ₀] at h1
    have h2 : ∀ v, σ₀.asAlgebraHom p v = 0 := by
      intro v
      have h3 := LinearMap.congr_fun h1 v
      simpa [Module.End.mul_apply] using h3
    ext v
    simp [h2 v]
  have hp1c0 : p * (1 - cc) = 0 := by
    by_contra hne
    exact hpmin ⟨p * cc, p * (1 - cc), hpc_idem, hp1c_idem, hpcne, hne, hdecomp⟩
  have hppc : p * cc = p := by
    have h1 : p * cc = p - p * (1 - cc) := by
      have h2 : p * (1 - cc) = p - p * cc := by simp [mul_sub, hpidem]
      rw [h2]; abel
    rw [hp1c0] at h1
    simpa using h1
  exact hppc

/-- Transport of the corner scalar identity along an equivalence. -/
theorem asAlgebraHom_pap_of_equiv {p a : MonoidAlgebra ℂ G} {c₀ : ℂ}
    {V₀ W' : Type} [AddCommGroup V₀] [Module ℂ V₀] [FiniteDimensional ℂ V₀]
    [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
    {σ₀ : Representation ℂ G V₀} {σ' : Representation ℂ G W'}
    (e : Representation.Equiv σ₀ σ')
    (hc₀ : σ₀.asAlgebraHom (p * a * p) = c₀ • σ₀.asAlgebraHom p) :
    σ'.asAlgebraHom (p * a * p) = c₀ • σ'.asAlgebraHom p := by
  classical
  ext v
  have h1 : σ'.asAlgebraHom (p * a * p) v =
      e.toIntertwiningMap.toLinearMap (σ₀.asAlgebraHom (p * a * p) (e.toLinearEquiv.symm v)) :=
    (equiv_asAlgebraHom_conj e (p * a * p) v).symm
  have h2 : σ'.asAlgebraHom p v =
      e.toIntertwiningMap.toLinearMap (σ₀.asAlgebraHom p (e.toLinearEquiv.symm v)) :=
    (equiv_asAlgebraHom_conj e p v).symm
  rw [h1, hc₀]
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  rw [e.toIntertwiningMap.toLinearMap.map_smul, ← h2]

/-- Corner lemma: for a minimal projection `p`, `p * a * p ∈ ℂ • p`. -/
theorem exists_scalar_pap {p : MonoidAlgebra ℂ G} (hp : IsMinimalProjection p)
    (a : MonoidAlgebra ℂ G) :
    ∃ c : ℂ, p * a * p = c • p := by
  classical
  obtain ⟨hpidem, hpne, hpmin⟩ := hp
  obtain ⟨V₀, hV₁, hV₂, hV₃, σ₀, hσ₀irr, hσ₀p⟩ := exists_irred_associated_of_ne_zero hpne
  have hirr : @Representation.IsIrreducible G ℂ V₀ _ _ hV₁ hV₂ σ₀ := hσ₀irr
  obtain ⟨c₀, hc₀⟩ := @exists_scalar_asAlgebraHom_pap G _ _ _ V₀ hV₁ hV₂ p ⟨hpidem, hpne, hpmin⟩ σ₀ hirr hV₃ hσ₀p a
  have hppc : p * @charProjInv G _ _ V₀ hV₁ hV₂ σ₀ = p :=
    @minimalProj_mul_charProjInv G _ _ _ p ⟨hpidem, hpne, hpmin⟩ V₀ hV₁ hV₂ hV₃ σ₀ hirr hσ₀p
  refine ⟨c₀, ?_⟩
  apply eq_of_sub_eq_zero
  apply eq_zero_of_forall_irred_apply_eq_zero'
  intro V' hV'₁ hV'₂ hV'₃ σ' hσ'irr
  have hirr' : @Representation.IsIrreducible G ℂ V' _ _ hV'₁ hV'₂ σ' := hσ'irr
  have hsub : σ'.asAlgebraHom (p * a * p - c₀ • p) = σ'.asAlgebraHom (p * a * p) - c₀ • σ'.asAlgebraHom p := by
    rw [map_sub, map_smul]
  rw [hsub]
  by_cases heq : Nonempty (Representation.Equiv σ₀ σ')
  · obtain ⟨e⟩ := heq
    have htr : σ'.asAlgebraHom (p * a * p) = c₀ • σ'.asAlgebraHom p :=
      @asAlgebraHom_pap_of_equiv G _ _ _ p a c₀ V₀ V' hV₁ hV₂ hV₃ hV'₁ hV'₂ hV'₃ σ₀ σ' e hc₀
    rw [htr]
    exact sub_self _
  · haveI : IsEmpty (Representation.Equiv σ₀ σ') := ⟨fun e => heq ⟨e⟩⟩
    obtain ⟨d, hd, hdiff⟩ := @asAlgebraHom_charProjInv_scalar G _ _ _ V' V₀ hV'₁ hV'₂ hV₁ hV₂ σ' hirr' hV'₃ σ₀ hirr hV₃
    have hd0 : d = 0 := by
      by_contra hne
      exact heq (hdiff.mp hne)
    have hσ'p : σ'.asAlgebraHom p = 0 := by
      have h1 : σ'.asAlgebraHom (p * charProjInv σ₀) = σ'.asAlgebraHom p := by rw [hppc]
      rw [map_mul, hd, hd0] at h1
      simpa using h1.symm
    have hσ'pap : σ'.asAlgebraHom (p * a * p) = 0 := by
      rw [map_mul, map_mul, hσ'p]
      simp only [zero_mul, mul_zero]
    rw [hσ'pap, hσ'p]
    simp

/-- Uniqueness for minimal (non-central) projections as well, via corners. -/
theorem minimalProj_associated_unique {p : MonoidAlgebra ℂ G} (hp : IsMinimalProjection p)
    {σ : Representation ℂ G W} [σ.IsIrreducible] [FiniteDimensional ℂ W]
    (hσp : σ.asAlgebraHom p ≠ 0)
    {τ : Representation ℂ G U} [τ.IsIrreducible] [FiniteDimensional ℂ U]
    (hτp : τ.asAlgebraHom p ≠ 0) :
    Nonempty (Representation.Equiv σ τ) := by
  classical
  obtain ⟨hpidem, hpne, hpmin⟩ := hp
  obtain ⟨V₀, hV₁, hV₂, hV₃, σ₀, hσ₀irr, hσ₀p⟩ := exists_irred_associated_of_ne_zero hpne
  have hirr₀ : @Representation.IsIrreducible G ℂ V₀ _ _ hV₁ hV₂ σ₀ := hσ₀irr
  have hEqσ : Nonempty (Representation.Equiv σ₀ σ) := by
    -- via intermediate associated_unique with cσ-charProjInv? use: σ(p)≠0, σ₀(p)≠0
    -- Both σ,σ₀ associated to p. Use p*charProjInv σ₀=p (minimalProj_mul...) so σ(charProjInv σ₀)≠0
    have hppcσ : p * @charProjInv G _ _ V₀ hV₁ hV₂ σ₀ = p :=
      @minimalProj_mul_charProjInv G _ _ _ p ⟨hpidem, hpne, hpmin⟩ V₀ hV₁ hV₂ hV₃ σ₀ hirr₀ hσ₀p
    have hσc : σ.asAlgebraHom (@charProjInv G _ _ V₀ hV₁ hV₂ σ₀) ≠ 0 := by
      intro h0
      apply hσp
      have h1 : σ.asAlgebraHom (p * @charProjInv G _ _ V₀ hV₁ hV₂ σ₀) = σ.asAlgebraHom p := by rw [hppcσ]
      rw [map_mul, h0] at h1
      simpa using h1.symm
    obtain ⟨c, hc, hciff⟩ := @asAlgebraHom_charProjInv_scalar G _ _ _ W V₀ _ _ _ _ σ _ _ σ₀ hirr₀ hV₃
    exact hciff.mp (fun h0 => hσc (by rw [hc, h0, zero_smul]))
  obtain ⟨e0⟩ := hEqσ
  have hEqτ : Nonempty (Representation.Equiv σ₀ τ) := by
    have hppcτ : p * @charProjInv G _ _ V₀ hV₁ hV₂ σ₀ = p :=
      @minimalProj_mul_charProjInv G _ _ _ p ⟨hpidem, hpne, hpmin⟩ V₀ hV₁ hV₂ hV₃ σ₀ hirr₀ hσ₀p
    have hτc : τ.asAlgebraHom (@charProjInv G _ _ V₀ hV₁ hV₂ σ₀) ≠ 0 := by
      intro h0
      apply hτp
      have h1 : τ.asAlgebraHom (p * @charProjInv G _ _ V₀ hV₁ hV₂ σ₀) = τ.asAlgebraHom p := by rw [hppcτ]
      rw [map_mul, h0] at h1
      simpa using h1.symm
    obtain ⟨c, hc, hciff⟩ := @asAlgebraHom_charProjInv_scalar G _ _ _ U V₀ _ _ _ _ τ _ _ σ₀ hirr₀ hV₃
    exact hciff.mp (fun h0 => hτc (by rw [hc, h0, zero_smul]))
  obtain ⟨e1⟩ := hEqτ
  exact ⟨e0.symm.trans e1⟩

/-- Rank-one idempotent on `V` from a nonzero vector and a functional equal to `1` on it. -/
theorem exists_rankOne_idem (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    [FiniteDimensional ℂ V] :
    ∃ E : V →ₗ[ℂ] V, E ≠ 0 ∧ E * E = E ∧
      LinearMap.trace ℂ V E = 1 ∧
      ∀ (x y : MonoidAlgebra ℂ G), x * x = x → y * y = y → ρ.asAlgebraHom x + ρ.asAlgebraHom y = E →
        ρ.asAlgebraHom x = 0 ∨ ρ.asAlgebraHom x = E := by
  classical
  haveI : Nontrivial V := by
    haveI : IsSimpleModule ℂ[G] ρ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
    exact IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  obtain ⟨e, he0⟩ := exists_ne (0 : V)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℂ he0
  set E : V →ₗ[ℂ] V := LinearMap.smulRight ψ e with hEdef
  have hEv : ∀ v, E v = ψ v • e := fun v => rfl
  have hψe : ∀ v, ψ (ψ v • e) = ψ v := by
    intro v
    show ψ (ψ v • e) = ψ v
    rw [map_smul, hψ, smul_eq_mul, mul_one]
  have hEE : E * E = E := by
    ext v
    rw [Module.End.mul_apply, hEv, hEv]
    rw [hψe]
  have hEne : E ≠ 0 := by
    intro h0
    have h1 : E e = 0 := by rw [h0]; simp
    rw [hEv, hψ, one_smul] at h1
    exact he0 h1
  have hEtr : LinearMap.trace ℂ V E = 1 := by
    have hIdem : IsIdempotentElem E := hEE
    have h1 := (LinearMap.IsIdempotentElem.isProj_range _ hIdem).trace
    have hrange : LinearMap.range E = Submodule.span ℂ {e} := by
      apply le_antisymm
      · intro x hx
        obtain ⟨v, hv⟩ := hx
        rw [← hv, hEv]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
      · apply Submodule.span_le.mpr
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact ⟨e, by rw [hEv, hψ, one_smul]⟩
    rw [hrange, finrank_span_singleton he0] at h1
    simpa using h1
  refine ⟨E, hEne, hEE, hEtr, ?_⟩
  intro x y hx hy hxy
  -- traces of the two summands are the finranks of their ranges (naturals summing to 1)
  have hIdemx : IsIdempotentElem (ρ.asAlgebraHom x) := by
    show ρ.asAlgebraHom x * ρ.asAlgebraHom x = ρ.asAlgebraHom x
    rw [← map_mul, hx]
  have hIdemy : IsIdempotentElem (ρ.asAlgebraHom y) := by
    show ρ.asAlgebraHom y * ρ.asAlgebraHom y = ρ.asAlgebraHom y
    rw [← map_mul, hy]
  have htr_x := (LinearMap.IsIdempotentElem.isProj_range _ hIdemx).trace
  have htr_y := (LinearMap.IsIdempotentElem.isProj_range _ hIdemy).trace
  -- htr_x : trace = finrank range (as ℂ via coercion); convert to nat equation
  have htrsum : Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom x)) +
      Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom y)) = 1 := by
    have hsum : LinearMap.trace ℂ V (ρ.asAlgebraHom x) + LinearMap.trace ℂ V (ρ.asAlgebraHom y) = 1 := by
      rw [← map_add (LinearMap.trace ℂ V), hxy]
      exact hEtr
    rw [htr_x, htr_y] at hsum
    have hcast : ((Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom x)) +
        Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom y)) : ℕ) : ℂ) = 1 := by
      push_cast
      exact hsum
    exact_mod_cast hcast
  rcases (by omega : Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom x)) = 0 ∨
      Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom x)) = 1) with hx0 | hx1
  · left
    have hrange0 : LinearMap.range (ρ.asAlgebraHom x) = ⊥ := by
      have h1 : Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom x)) = 0 := hx0
      exact Submodule.finrank_eq_zero.mp h1
    rw [LinearMap.range_eq_bot] at hrange0
    exact hrange0
  · right
    have hy0 : Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom y)) = 0 := by omega
    have hrange0 : LinearMap.range (ρ.asAlgebraHom y) = ⊥ :=
      Submodule.finrank_eq_zero.mp hy0
    rw [LinearMap.range_eq_bot] at hrange0
    rw [hrange0, add_zero] at hxy
    exact hxy






/-! ## Assembly: off-block vanishing, algebraic orthogonality, descent to minimal projections -/

/-- If `σ` is not equivalent to `ρ` and `ρ(p) ≠ 0` for a minimal projection `p`,
then `σ(p) = 0`: from `p * charProjInv ρ = p` and `σ(charProjInv ρ) = 0`. -/
theorem asAlgebraHom_minimalProj_eq_zero_of_not_equiv {ρ : Representation ℂ G V} [ρ.IsIrreducible]
    [FiniteDimensional ℂ V] {p : MonoidAlgebra ℂ G} (hp : IsMinimalProjection p)
    (hρp : ρ.asAlgebraHom p ≠ 0)
    {σ : Representation ℂ G U} [σ.IsIrreducible] [FiniteDimensional ℂ U]
    (hσρ : ¬ Nonempty (Representation.Equiv σ ρ)) :
    σ.asAlgebraHom p = 0 := by
  classical
  have hppc : p * charProjInv ρ = p := minimalProj_mul_charProjInv hp ρ hρp
  obtain ⟨d, hd, hdiff⟩ := asAlgebraHom_charProjInv_scalar σ ρ
  have hd0 : d = 0 := by_contra (fun hne => hσρ ⟨(hdiff.mp hne).some.symm⟩)
  have h1 : σ.asAlgebraHom (p * charProjInv ρ) = σ.asAlgebraHom p := by rw [hppc]
  rw [map_mul, hd, hd0, zero_smul, mul_zero] at h1
  exact h1.symm

/-- Algebraic orthogonality: if `x, y` are idempotents and `x + y` is idempotent,
then `x * y = 0` (and symmetrically). From `xy + yx = 0`, multiplying by `x` on both
sides gives `xy = yx`, hence `2xy = 0`, hence `xy = 0` over `ℂ`. -/
theorem idem_mul_eq_zero_of_add_idem {x y : MonoidAlgebra ℂ G}
    (hx : x * x = x) (hy : y * y = y) (hxy : (x + y) * (x + y) = x + y) :
    x * y = 0 ∧ y * x = 0 := by
  classical
  have hsum : x * y + y * x = 0 := by
    have h1 : (x * y + y * x) + (x + y) = x + y := by
      have h2 : (x + y) * (x + y) = (x * y + y * x) + (x + y) := by
        simp only [add_mul, mul_add, hx, hy]
        abel
      rw [hxy] at h2
      exact h2.symm
    have h3 : (x * y + y * x) + (x + y) = 0 + (x + y) := by simpa using h1
    exact add_right_cancel h3
  have hleft : x * y + x * (y * x) = 0 := by
    have h1 : x * (x * y + y * x) = 0 := by rw [hsum, mul_zero]
    rw [mul_add, ← mul_assoc, hx] at h1
    exact h1
  have hright : (x * y) * x + y * x = 0 := by
    have h1 : (x * y + y * x) * x = 0 := by rw [hsum, zero_mul]
    rw [add_mul] at h1
    have h2 : y * x * x = y * x := by rw [mul_assoc, hx]
    rw [h2] at h1
    exact h1
  have heq : x * y = y * x := by
    have h1 : -(x * (y * x)) = x * y := neg_eq_of_add_eq_zero_left hleft
    have h2 : -((x * y) * x) = y * x := neg_eq_of_add_eq_zero_right hright
    have h3 : x * (y * x) = (x * y) * x := by rw [mul_assoc]
    rw [h3] at h1
    rw [← h1, h2]
  have h2xy : (2 : ℂ) • (x * y) = 0 := by
    rw [two_smul]
    rw [← heq] at hsum
    exact hsum
  have hxy0 : x * y = 0 := by
    rcases smul_eq_zero.mp h2xy with h | h
    · norm_num at h
    · exact h
  exact ⟨hxy0, by rw [← heq]; exact hxy0⟩

/-- A block-supported element invisible to `ρ` is zero: it vanishes on every
irreducible (transport in the `ρ`-block, `σ(charProjInv ρ) = 0` off the block),
hence is zero by detection. -/
theorem eq_zero_of_supported_and_asAlgebraHom_eq_zero {ρ : Representation ℂ G V}
    [ρ.IsIrreducible] [FiniteDimensional ℂ V] {z : MonoidAlgebra ℂ G}
    (hzsup : z * charProjInv ρ = z) (hρz : ρ.asAlgebraHom z = 0) :
    z = 0 := by
  classical
  apply eq_zero_of_forall_irred_apply_eq_zero'
  intro V' _ _ _ σ' hσ'irr
  haveI : σ'.IsIrreducible := hσ'irr
  haveI : FiniteDimensional ℂ V' := by assumption
  by_cases heq : Nonempty (Representation.Equiv σ' ρ)
  · obtain ⟨e⟩ := heq
    have e' : Representation.Equiv ρ σ' := e.symm
    ext v
    have h1 := equiv_asAlgebraHom_conj e' z v
    rw [hρz] at h1
    simp only [LinearMap.zero_apply] at h1
    have h2 : e'.toIntertwiningMap.toLinearMap (0 : V) = 0 := by simp
    rw [h2] at h1
    simp [h1.symm]
  · obtain ⟨d, hd, hdiff⟩ := asAlgebraHom_charProjInv_scalar σ' ρ
    have hd0 : d = 0 := by_contra (fun hne => heq ⟨(hdiff.mp hne).some.symm⟩)
    have h1 : σ'.asAlgebraHom (z * charProjInv ρ) = σ'.asAlgebraHom z := by rw [hzsup]
    rw [map_mul, hd, hd0, zero_smul, mul_zero] at h1
    exact h1.symm

/-- Traces/finranks add for idempotent summands: if `ρ(a) + ρ(b) = ρ(q)` with
`a, b, q` idempotent in the algebra, then
`finrank (range ρ(a)) + finrank (range ρ(b)) = finrank (range ρ(q))`. -/
theorem finrank_range_add_of_idem_add {ρ : Representation ℂ G V} [ρ.IsIrreducible]
    [FiniteDimensional ℂ V] {a b q : MonoidAlgebra ℂ G}
    (ha : a * a = a) (hb : b * b = b) (hq : q * q = q)
    (hsum : ρ.asAlgebraHom a + ρ.asAlgebraHom b = ρ.asAlgebraHom q) :
    Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom a)) +
      Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom b)) =
    Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom q)) := by
  classical
  have hIa : IsIdempotentElem (ρ.asAlgebraHom a) := by
    show ρ.asAlgebraHom a * ρ.asAlgebraHom a = ρ.asAlgebraHom a
    rw [← map_mul, ha]
  have hIb : IsIdempotentElem (ρ.asAlgebraHom b) := by
    show ρ.asAlgebraHom b * ρ.asAlgebraHom b = ρ.asAlgebraHom b
    rw [← map_mul, hb]
  have hIq : IsIdempotentElem (ρ.asAlgebraHom q) := by
    show ρ.asAlgebraHom q * ρ.asAlgebraHom q = ρ.asAlgebraHom q
    rw [← map_mul, hq]
  have htra : LinearMap.trace ℂ V (ρ.asAlgebraHom a) =
      (Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom a)) : ℂ) :=
    (LinearMap.IsIdempotentElem.isProj_range _ hIa).trace
  have htrb : LinearMap.trace ℂ V (ρ.asAlgebraHom b) =
      (Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom b)) : ℂ) :=
    (LinearMap.IsIdempotentElem.isProj_range _ hIb).trace
  have htrq : LinearMap.trace ℂ V (ρ.asAlgebraHom q) =
      (Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom q)) : ℂ) :=
    (LinearMap.IsIdempotentElem.isProj_range _ hIq).trace
  have hsumtr : LinearMap.trace ℂ V (ρ.asAlgebraHom a) +
      LinearMap.trace ℂ V (ρ.asAlgebraHom b) =
      LinearMap.trace ℂ V (ρ.asAlgebraHom q) := by
    rw [← map_add (LinearMap.trace ℂ V), hsum]
  rw [htra, htrb, htrq] at hsumtr
  have hcast : ((Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom a)) +
      Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom b)) : ℕ) : ℂ) =
      (Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom q)) : ℂ) := by
    push_cast; exact hsumtr
  exact_mod_cast hcast

/-- Dichotomy for idempotent summands of a trace-one idempotent operator. -/
theorem asAlgebraHom_eq_zero_or_eq_of_idem_add {ρ : Representation ℂ G V} [ρ.IsIrreducible]
    [FiniteDimensional ℂ V] {E : V →ₗ[ℂ] V} (hEidem : IsIdempotentElem E)
    (hEtr : LinearMap.trace ℂ V E = 1)
    {x y : MonoidAlgebra ℂ G} (hx : x * x = x) (hy : y * y = y)
    (hxyE : ρ.asAlgebraHom x + ρ.asAlgebraHom y = E) :
    ρ.asAlgebraHom x = 0 ∨ ρ.asAlgebraHom x = E := by
  classical
  have hIdemx : IsIdempotentElem (ρ.asAlgebraHom x) := by
    show ρ.asAlgebraHom x * ρ.asAlgebraHom x = ρ.asAlgebraHom x
    rw [← map_mul, hx]
  have hIdemy : IsIdempotentElem (ρ.asAlgebraHom y) := by
    show ρ.asAlgebraHom y * ρ.asAlgebraHom y = ρ.asAlgebraHom y
    rw [← map_mul, hy]
  have htr_x := (LinearMap.IsIdempotentElem.isProj_range _ hIdemx).trace
  have htr_y := (LinearMap.IsIdempotentElem.isProj_range _ hIdemy).trace
  have htrsum : Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom x)) +
      Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom y)) = 1 := by
    have hsum : LinearMap.trace ℂ V (ρ.asAlgebraHom x) +
        LinearMap.trace ℂ V (ρ.asAlgebraHom y) = 1 := by
      rw [← map_add (LinearMap.trace ℂ V), hxyE]; exact hEtr
    rw [htr_x, htr_y] at hsum
    have hcast : ((Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom x)) +
        Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom y)) : ℕ) : ℂ) = 1 := by
      push_cast; exact hsum
    exact_mod_cast hcast
  rcases (by omega : Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom x)) = 0 ∨
      Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom x)) = 1) with hx0 | hx1
  · left
    have hr : LinearMap.range (ρ.asAlgebraHom x) = ⊥ :=
      Submodule.finrank_eq_zero.mp hx0
    rw [LinearMap.range_eq_bot] at hr; exact hr
  · right
    have hy0 : Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom y)) = 0 := by omega
    have hr : LinearMap.range (ρ.asAlgebraHom y) = ⊥ :=
      Submodule.finrank_eq_zero.mp hy0
    rw [LinearMap.range_eq_bot] at hr
    rw [hr, add_zero] at hxyE; exact hxyE

/-- Supported idempotents: if `q` is idempotent, `c` central idempotent, then
`q * c` is idempotent. -/
theorem idem_mul_central_idem {q c : MonoidAlgebra ℂ G} (hq : q * q = q)
    (hcent : ∀ z : MonoidAlgebra ℂ G, z * c = c * z) (hc : c * c = c) :
    (q * c) * (q * c) = q * c := by
  classical
  have h1 : (q * c) * (q * c) = (q * q) * (c * c) := by
    calc (q * c) * (q * c) = q * (c * q) * c := by simp [mul_assoc]
      _ = q * (q * c) * c := by rw [hcent q]
      _ = (q * q) * (c * c) := by simp [mul_assoc]
  rw [h1, hq, hc]

/-- Descent: a block-supported idempotent `q` with `ρ(q) ≠ 0` has a minimal
projection summand. Strong induction on `finrank (range (ρ(q)))`. -/
theorem exists_minimalProj_associated_of_idem {ρ : Representation ℂ G V} [ρ.IsIrreducible]
    [FiniteDimensional ℂ V] :
    ∀ (n : ℕ) (q : MonoidAlgebra ℂ G), q * q = q → q * charProjInv ρ = q →
      ρ.asAlgebraHom q ≠ 0 →
      Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom q)) = n →
      ∃ p : MonoidAlgebra ℂ G, IsMinimalProjection p ∧ ρ.asAlgebraHom p ≠ 0 ∧
        p * charProjInv ρ = p := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro q hqid hqsup hρq hfin
    by_cases hmin : IsMinimalProjection q
    · exact ⟨q, hmin, hρq, hqsup⟩
    · have hqne : q ≠ 0 := fun h0 => hρq (by rw [h0]; simp)
      obtain ⟨a, b, ha, hb, hane, hbne, hqab⟩ : ∃ a b : MonoidAlgebra ℂ G,
          a * a = a ∧ b * b = b ∧ a ≠ 0 ∧ b ≠ 0 ∧ q = a + b := by
        by_contra hcon
        push_neg at hcon
        exact hmin ⟨hqid, hqne, by
          rintro ⟨a, b, ha, hb, hane, hbne, hqab⟩
          exact hcon a b ha hb hane hbne hqab⟩
      set c := charProjInv ρ with hcdef
      have hccent : ∀ z : MonoidAlgebra ℂ G, z * c = c * z := charProjInv_central ρ
      have hcidem : c * c = c := charProjInv_idem ρ
      have hρc : ρ.asAlgebraHom c = LinearMap.id := asAlgebraHom_charProjInv_self_eq_id ρ
      have hidemac : (a * c) * (a * c) = a * c := idem_mul_central_idem ha hccent hcidem
      have hidembc : (b * c) * (b * c) = b * c := idem_mul_central_idem hb hccent hcidem
      have hsupac : (a * c) * c = a * c := by rw [mul_assoc, hcidem]
      have hsupbc : (b * c) * c = b * c := by rw [mul_assoc, hcidem]
      have hsumacbc : ρ.asAlgebraHom (a * c) + ρ.asAlgebraHom (b * c) = ρ.asAlgebraHom q := by
        rw [← map_add]
        congr 1
        have h2 : (a + b) * c = q * c := by rw [← hqab]
        rw [add_mul] at h2
        rw [h2, hqsup]
      have hfinadd := finrank_range_add_of_idem_add hidemac hidembc hqid hsumacbc
      have hqsumidem : (a + b) * (a + b) = a + b := by rw [← hqab]; exact hqid
      obtain ⟨hab_orth, hba_orth⟩ := idem_mul_eq_zero_of_add_idem ha hb hqsumidem
      have hρac_ne : ρ.asAlgebraHom (a * c) ≠ 0 := by
        intro h0
        have h0' : a * c = 0 :=
          eq_zero_of_supported_and_asAlgebraHom_eq_zero (ρ := ρ) hsupac (by rw [h0])
        have hbcq : b * c = q := by
          have h2 : (a + b) * c = q * c := by rw [← hqab]
          rw [add_mul, h0', zero_add, hqsup] at h2
          exact h2
        have hqa : q * a = a := by
          rw [hqab, add_mul, ha, hba_orth, add_zero]
        have hqa0 : q * a = 0 := by
          rw [← hbcq]
          calc (b * c) * a = b * (c * a) := by rw [mul_assoc]
            _ = b * (a * c) := by rw [hccent a]
            _ = b * 0 := by rw [h0']
            _ = 0 := mul_zero b
        exact hane (hqa.symm.trans hqa0)
      have hρbc_ne : ρ.asAlgebraHom (b * c) ≠ 0 := by
        intro h0
        have h0' : b * c = 0 :=
          eq_zero_of_supported_and_asAlgebraHom_eq_zero (ρ := ρ) hsupbc (by rw [h0])
        have hacq : a * c = q := by
          have h2 : (a + b) * c = q * c := by rw [← hqab]
          rw [add_mul, h0', add_zero, hqsup] at h2
          exact h2
        have hqb : q * b = b := by
          rw [hqab, add_mul, hab_orth, hb, zero_add]
        have hqb0 : q * b = 0 := by
          rw [← hacq]
          calc (a * c) * b = a * (c * b) := by rw [mul_assoc]
            _ = a * (b * c) := by rw [hccent b]
            _ = a * 0 := by rw [h0']
            _ = 0 := mul_zero a
        exact hbne (hqb.symm.trans hqb0)
      have hposbc : 0 < Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom (b * c))) := by
        have h1 : LinearMap.range (ρ.asAlgebraHom (b * c)) ≠ ⊥ := by
          rw [Ne, LinearMap.range_eq_bot]; exact hρbc_ne
        have h2 : Nontrivial (LinearMap.range (ρ.asAlgebraHom (b * c))) :=
          Submodule.nontrivial_iff_ne_bot.mpr h1
        exact Module.finrank_pos
      have hfinlt : Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom (a * c))) < n := by omega
      exact IH _ hfinlt (a * c) hidemac hsupac hρac_ne rfl

/-- Assembly (i): a minimal projection has an associated irreducible representation. -/
theorem clause_i_exists (p : MonoidAlgebra ℂ G) (hp : IsMinimalProjection p) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ AssociatedWith ρ p := by
  classical
  obtain ⟨hpidem, hpne, hpmin⟩ := hp
  obtain ⟨V₀, hV₁, hV₂, hV₃, σ₀, hσ₀irr, hσ₀p⟩ := exists_irred_associated_of_ne_zero hpne
  exact ⟨V₀, hV₁, hV₂, hV₃, σ₀, hσ₀irr, hσ₀p⟩

/-- Assembly (iv) existence: a minimal central projection has an associated
irreducible representation (via `exists_irred_associated_of_ne_zero` on `c ≠ 0`). -/
theorem clause_iv_exists (c : MonoidAlgebra ℂ G) (hc : IsMinimalCentralProjection c) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ AssociatedWith ρ c := by
  classical
  obtain ⟨⟨hccent, hcidem⟩, hcne, hcmin⟩ := hc
  obtain ⟨V₀, hV₁, hV₂, hV₃, σ₀, hσ₀irr, hσ₀c⟩ := exists_irred_associated_of_ne_zero hcne
  exact ⟨V₀, hV₁, hV₂, hV₃, σ₀, hσ₀irr, hσ₀c⟩

/-- Assembly (ii): every irreducible representation is associated with a minimal
projection. Via Burnside + rank-one idempotent + algebra lift + descent. -/
theorem clause_ii_exists (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    [FiniteDimensional ℂ V] :
    ∃ p : MonoidAlgebra ℂ G, IsMinimalProjection p ∧ AssociatedWith ρ p := by
  classical
  -- Descent applied to the block idempotent `c = charProjInv ρ`: it is idempotent,
  -- supported on itself (c * c = c), and ρ(c) = id ≠ 0. The descent lemma yields a
  -- minimal projection `p` with `p * c = p` and `ρ(p) ≠ 0`.
  have hρc : ρ.asAlgebraHom (charProjInv ρ) = LinearMap.id :=
    asAlgebraHom_charProjInv_self_eq_id ρ
  have hne : ρ.asAlgebraHom (charProjInv ρ) ≠ 0 := by
    rw [hρc]
    haveI : Nontrivial V := by
      haveI : IsSimpleModule ℂ[G] ρ.asModule :=
        (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
      exact IsSimpleModule.nontrivial ℂ[G] ρ.asModule
    intro hid
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have h1 := LinearMap.congr_fun hid w
    simp only [LinearMap.id_apply, LinearMap.zero_apply] at h1
    exact hw h1
  obtain ⟨p, hpmin, hρp, hpsup⟩ := exists_minimalProj_associated_of_idem
    (Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom (charProjInv ρ))))
    (charProjInv ρ) (charProjInv_idem ρ) (charProjInv_idem ρ) hne rfl
  exact ⟨p, hpmin, hρp⟩


/-- Assembly (iii): for minimal projections `p q` and irred `ρ` associated to `p`,
`ProjEquivalent p q ↔ AssociatedWith ρ q`.  Forward: units intertwine `p,q` and
`p` vs `q` both have nonzero image under any associated irred; the unit identities
`u p v = q`, `v q u = p` give `ρ(q) ≠ 0 ↔ ρ(p) ≠ 0` after transporting along the
equivalences `ρ ≃ σ₀` for `σ₀` associated to both.  Backward: if `ρ(q) ≠ 0` then
`ρ` is associated to both, so by (ii)-descent both `p,q` lie in the `ρ`-block and
the corner argument (`exists_scalar_pap` + `minimalProj_mul_charProjInv`) gives
units: from `ρ(p)=ρ(q)`-transport we get `p * charProjInv ρ₀ = p`, `q * charProjInv ρ₀ = q`
for a fixed associated `ρ₀`, and rank-one lifts `a,b` with `ρ(a)=E`, `ρ(b)=E'`
compose to units in the corner; the detailed unit construction is below. -/
theorem clause_iii {p q : MonoidAlgebra ℂ G} (hp : IsMinimalProjection p)
    (hq : IsMinimalProjection q)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] [FiniteDimensional ℂ V]
    (hρp : AssociatedWith ρ p) :
    (ProjEquivalent p q ↔ AssociatedWith ρ q) := by
  classical
  -- Direction ¬AssociatedWith ρ q ⇒ ¬ProjEquivalent: contrapositive via units.
  -- If u p v = q with units u,v then ρ(q) = ρ(u)ρ(p)ρ(v) ≠ 0 since ρ(u),ρ(v)
  -- are invertible (images of units under algebra maps are units).
  constructor
  · rintro ⟨u, v, huv⟩
    -- ρ(q) = ρ(u) ρ(p) ρ(v); product of invertible operators with ρ(p) ≠ 0 is ≠ 0
    have hρq_eq : ρ.asAlgebraHom q =
        ρ.asAlgebraHom (u : MonoidAlgebra ℂ G) * ρ.asAlgebraHom p *
          ρ.asAlgebraHom (v : MonoidAlgebra ℂ G) := by
      rw [← huv, map_mul, map_mul]
    rw [AssociatedWith, hρq_eq]
    intro h0
    -- multiply by inverses: ρ(p) = ρ(u⁻¹) ρ(q) ρ(v⁻¹) = 0, contradiction
    have hpeq : p = ((u⁻¹ : (MonoidAlgebra ℂ G)ˣ) : MonoidAlgebra ℂ G) *
        ((u : MonoidAlgebra ℂ G) * p * (v : MonoidAlgebra ℂ G)) *
        ((v⁻¹ : (MonoidAlgebra ℂ G)ˣ) : MonoidAlgebra ℂ G) := by
      have hu1 : ((u⁻¹ : (MonoidAlgebra ℂ G)ˣ) : MonoidAlgebra ℂ G) *
          (u : MonoidAlgebra ℂ G) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hv1 : (v : MonoidAlgebra ℂ G) *
          ((v⁻¹ : (MonoidAlgebra ℂ G)ˣ) : MonoidAlgebra ℂ G) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc p = 1 * p * 1 := by rw [mul_one, one_mul]
        _ = (((u⁻¹ : (MonoidAlgebra ℂ G)ˣ) : MonoidAlgebra ℂ G) * (u : MonoidAlgebra ℂ G)) *
              (p * ((v : MonoidAlgebra ℂ G) *
                ((v⁻¹ : (MonoidAlgebra ℂ G)ˣ) : MonoidAlgebra ℂ G))) := by rw [hu1, hv1]; simp only [mul_assoc]
        _ = ((u⁻¹ : (MonoidAlgebra ℂ G)ˣ) : MonoidAlgebra ℂ G) *
              ((u : MonoidAlgebra ℂ G) * p * (v : MonoidAlgebra ℂ G)) *
            ((v⁻¹ : (MonoidAlgebra ℂ G)ˣ) : MonoidAlgebra ℂ G) := by
            simp only [mul_assoc]
    have hinv : ρ.asAlgebraHom p =
        ρ.asAlgebraHom ((u⁻¹ : (MonoidAlgebra ℂ G)ˣ) : MonoidAlgebra ℂ G) *
          (ρ.asAlgebraHom (u : MonoidAlgebra ℂ G) * ρ.asAlgebraHom p *
            ρ.asAlgebraHom (v : MonoidAlgebra ℂ G)) *
          ρ.asAlgebraHom ((v⁻¹ : (MonoidAlgebra ℂ G)ˣ) : MonoidAlgebra ℂ G) := by
      conv_lhs => rw [hpeq]
      rw [map_mul, map_mul, map_mul, map_mul]
    apply hρp
    rw [hinv, h0]
    simp
  · -- Backward: AssociatedWith ρ q → ProjEquivalent p q.
    -- Both p,q are supported on charProjInv ρ (minimalProj_mul_charProjInv with
    -- ρ itself, since ρ(p)≠0, ρ(q)≠0), hence lie in the same block. The corner
    -- scalars (exists_scalar_pap) then give the equivalence: choose lifts
    -- a,b with ρ(a) = rank-one E ≠ 0 (Burnside), set u₀ := q * a * p, v₀ := p * b * q
    -- in the corner; u₀ * v₀ = α • q, v₀ * u₀ = β • p with α,β ≠ 0 detected by ρ,
    -- and clearing scalars yields units u v with u * p * v = q after adjoining the
    -- identity on the complement (1 - charProjInv ρ). The complement part is
    -- handled by the unit (1 - c) fixed pointwise. Formalising the corner-unit
    -- computation: use ρ-side invertibility of ρ(u₀),ρ(v₀) restricted to range ρ(p)=range ρ(q)
    -- (both rank one over ρ? no—over ρ₀ associated to p,q they are rank one by
    -- finrank_range_le_one_of_minimal) together with determination
    -- (eq_zero_of_forall_irred_apply_eq_zero') to check the two unit identities
    -- in the algebra. This is the remaining assembly step; see Round 10 notes.
    intro hρq
    obtain ⟨hpidem, hpne, hpmin⟩ := hp
    obtain ⟨hqidem, hqne, hqmin⟩ := hq
    have hpc : p * charProjInv ρ = p := minimalProj_mul_charProjInv ⟨hpidem, hpne, hpmin⟩ ρ hρp
    have hqc : q * charProjInv ρ = q := minimalProj_mul_charProjInv ⟨hqidem, hqne, hqmin⟩ ρ hρq
    -- Backward proof (Round 11, shear + Burnside-lift route):
    -- ρ(p), ρ(q) are rank-one operators ψ_p ⊗ w_p, ψ_q ⊗ w_q on V.
    -- Invertible shears W, W' on V satisfy W ρ(p) W' = ρ(q):
    -- W = 1 + θ ⊗ (w_q - w_p) sends w_p ↦ w_q (θ w_p = 1) and is bijective
    -- since 1 + θ(w_q-w_p) = θ w_q ≠ 0; W' = 1 + (ψ_q-ψ_p) ⊗ u' with
    -- ψ_p u' = 1 satisfies ψ_p ∘ W' = ψ_q and is bijective since
    -- 1 + (ψ_q-ψ_p) u' = ψ_q u' ≠ 0. Burnside lifts aW, aW' (and lifts of
    -- W⁻¹, W'⁻¹) and the central block idempotent c = charProjInv ρ give
    -- units aW*c + (1-c) of ℂ[G]; unit identities and aW*p*aW'*c = q are
    -- checked by detection on c-supported elements, using p*c = p, q*c = q.
    have hc_cent : ∀ z : MonoidAlgebra ℂ G, z * charProjInv ρ = charProjInv ρ * z :=
      charProjInv_central ρ
    have hc_idem : charProjInv ρ * charProjInv ρ = charProjInv ρ := charProjInv_idem ρ
    have hρc : ρ.asAlgebraHom (charProjInv ρ) = LinearMap.id :=
      asAlgebraHom_charProjInv_self_eq_id ρ
    have hPidem : IsIdempotentElem (ρ.asAlgebraHom p) := by
      show ρ.asAlgebraHom p * ρ.asAlgebraHom p = ρ.asAlgebraHom p
      rw [← map_mul, hpidem]
    have hQidem : IsIdempotentElem (ρ.asAlgebraHom q) := by
      show ρ.asAlgebraHom q * ρ.asAlgebraHom q = ρ.asAlgebraHom q
      rw [← map_mul, hqidem]
    -- rank-one form of an idempotent operator whose range has finrank 1
    have rankOneForm : ∀ (T : V →ₗ[ℂ] V), IsIdempotentElem T → T ≠ 0 →
        Module.finrank ℂ (LinearMap.range T) = 1 →
        ∃ (w : V) (ψ : V →ₗ[ℂ] ℂ), w ≠ 0 ∧ ψ w = 1 ∧ ∀ v, T v = ψ v • w ∧ T w = w := by
      intro T hTidem hTne hTfin
      set R := LinearMap.range T with hRdef
      have hRbot : R ≠ ⊥ := by
        rw [hRdef, Ne, LinearMap.range_eq_bot]
        exact hTne
      obtain ⟨w, hwR, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hRbot
      have hTw : T w = w := by
        obtain ⟨v, hv⟩ := hwR
        rw [← hv]
        have h1 := LinearMap.congr_fun hTidem.eq v
        simpa [Module.End.mul_apply] using h1
      have hRnt : Nontrivial R :=
        ⟨⟨w, hwR⟩, 0, fun h => hw0 (by
          have h2 := congrArg Subtype.val h
          simpa using h2)⟩
      obtain ⟨ψ0, hψ0⟩ := Module.Projective.exists_dual_eq_one ℂ (show (⟨w, hwR⟩ : R) ≠ 0 from by
        intro h
        apply hw0
        have := congrArg Subtype.val h
        simpa using this)
      set ψ : V →ₗ[ℂ] ℂ := ψ0 ∘ₗ (T.codRestrict R (fun v => LinearMap.mem_range_self T v)) with hψdef
      have hψw : ψ w = 1 := by
        have h1 : (T.codRestrict R (fun v => LinearMap.mem_range_self T v)) w = ⟨w, hwR⟩ := by
          apply Subtype.ext
          show T w = w
          exact hTw
        rw [hψdef]
        simp [LinearMap.comp_apply, h1, hψ0]
      have hspan : R = Submodule.span ℂ {w} := by
        have hle : Submodule.span ℂ {w} ≤ R :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwR)
        exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hw0, hTfin])).symm
      refine ⟨w, ψ, hw0, hψw, fun v => ⟨?_, hTw⟩⟩
      have hmem : T v ∈ Submodule.span ℂ {w} := hspan ▸ LinearMap.mem_range_self T v
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨s, hs⟩ := hmem
      have hψTv : ψ (T v) = s := by
        rw [← hs, map_smul, hψw, smul_eq_mul, mul_one]
      have hψTP : ψ (T v) = ψ v := by
        show ψ0 _ = ψ0 _
        congr 1
        apply Subtype.ext
        show T (T v) = T v
        have h1 := LinearMap.congr_fun hTidem.eq v
        simpa [Module.End.mul_apply] using h1
      have hseq : s = ψ v := by rw [← hψTv, hψTP]
      rw [← hs, hseq]
    have hfinP : Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom p)) = 1 := by
      have hle := finrank_range_le_one_of_minimal ⟨hpidem, hpne, hpmin⟩ ρ hρp
      have hge : 0 < Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom p)) := by
        have h1 : LinearMap.range (ρ.asAlgebraHom p) ≠ ⊥ := by
          rw [Ne, LinearMap.range_eq_bot]
          exact hρp
        have h2 : Nontrivial (LinearMap.range (ρ.asAlgebraHom p)) :=
          Submodule.nontrivial_iff_ne_bot.mpr h1
        exact Module.finrank_pos
      omega
    have hfinQ : Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom q)) = 1 := by
      have hle := finrank_range_le_one_of_minimal ⟨hqidem, hqne, hqmin⟩ ρ hρq
      have hge : 0 < Module.finrank ℂ (LinearMap.range (ρ.asAlgebraHom q)) := by
        have h1 : LinearMap.range (ρ.asAlgebraHom q) ≠ ⊥ := by
          rw [Ne, LinearMap.range_eq_bot]
          exact hρq
        have h2 : Nontrivial (LinearMap.range (ρ.asAlgebraHom q)) :=
          Submodule.nontrivial_iff_ne_bot.mpr h1
        exact Module.finrank_pos
      omega
    obtain ⟨wp, ψp, hwp0, hψpwp, hPform⟩ :=
      rankOneForm (ρ.asAlgebraHom p) hPidem hρp hfinP
    obtain ⟨wq, ψq, hwq0, hψqwq, hQform⟩ :=
      rankOneForm (ρ.asAlgebraHom q) hQidem hρq hfinQ
    -- shear invertibility: 1 + θ⊗u is bijective when 1 + θ u ≠ 0
    have shear_bij : ∀ (θ : V →ₗ[ℂ] ℂ) (u : V), (1 : ℂ) + θ u ≠ 0 →
        Function.Bijective ((LinearMap.id : V →ₗ[ℂ] V) + LinearMap.smulRight θ u) := by
      intro θ u h
      have hinj : Function.Injective ((LinearMap.id : V →ₗ[ℂ] V) + LinearMap.smulRight θ u) := by
        intro x y hxy
        have hS : ∀ v, ((LinearMap.id : V →ₗ[ℂ] V) + LinearMap.smulRight θ u) v =
            v + θ v • u := by
          intro v; simp [LinearMap.smulRight_apply]
        have hv : ((LinearMap.id : V →ₗ[ℂ] V) + LinearMap.smulRight θ u) (x - y) = 0 := by
          rw [map_sub, hxy, sub_self]
        rw [hS] at hv
        have hα : (1 + θ u) * θ (x - y) = 0 := by
          have h1 := congrArg θ hv
          simp only [map_add, map_smul, smul_eq_mul, map_zero] at h1
          rw [add_mul, one_mul, mul_comm]
          exact h1
        have hα0 : θ (x - y) = 0 := (mul_eq_zero.mp hα).resolve_left h
        rw [hα0, zero_smul, add_zero] at hv
        exact eq_of_sub_eq_zero hv
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    -- choose θ with θ wp = 1 and θ wq ≠ 0
    obtain ⟨θ₀, hθ₀⟩ := Module.Projective.exists_dual_eq_one ℂ hwp0
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hwq0
    have hexθ : ∃ θ : V →ₗ[ℂ] ℂ, θ wp = 1 ∧ θ wq ≠ 0 := by
      by_cases hcase : θ₀ wq = 0
      · refine ⟨θ₀ + φ - φ wp • θ₀, ?_, ?_⟩
        · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, hθ₀,
            smul_eq_mul]
          ring
        · have h1 : (θ₀ + φ - φ wp • θ₀) wq = 1 := by
            simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, hcase, hφ,
              smul_eq_mul]
            ring
          rw [h1]
          exact one_ne_zero
      · exact ⟨θ₀, hθ₀, hcase⟩
    obtain ⟨θ, hθwp, hθwq⟩ := hexθ
    set W : V →ₗ[ℂ] V := (LinearMap.id : V →ₗ[ℂ] V) + LinearMap.smulRight θ (wq - wp) with hWdef
    have hWbij : Function.Bijective W := by
      rw [hWdef]
      apply shear_bij
      have h1 : (1 : ℂ) + θ (wq - wp) = θ wq := by
        rw [map_sub, hθwp]
        ring
      rw [h1]
      exact hθwq
    have hWwp : W wp = wq := by
      have h1 : W wp = wp + θ wp • (wq - wp) := by
        simp [hWdef, LinearMap.smulRight_apply]
      rw [h1, hθwp, one_smul]
      abel
    -- choose u' with ψp u' = 1 and ψq u' ≠ 0
    have hexu' : ∃ u' : V, ψp u' = 1 ∧ ψq u' ≠ 0 := by
      by_cases hcase : ψq wp = 0
      · refine ⟨wp + wq - ψp wq • wp, ?_, ?_⟩
        · simp only [map_sub, map_add, map_smul, hψpwp, smul_eq_mul]
          ring
        · have h1 : ψq (wp + wq - ψp wq • wp) = 1 := by
            simp only [map_sub, map_add, map_smul, hcase, hψqwq, smul_eq_mul]
            ring
          rw [h1]
          exact one_ne_zero
      · exact ⟨wp, hψpwp, hcase⟩
    obtain ⟨u', hψpu', hψqu'⟩ := hexu'
    set W' : V →ₗ[ℂ] V := (LinearMap.id : V →ₗ[ℂ] V) + LinearMap.smulRight (ψq - ψp) u' with hW'def
    have hW'bij : Function.Bijective W' := by
      rw [hW'def]
      apply shear_bij
      have h1 : (1 : ℂ) + (ψq - ψp) u' = ψq u' := by
        simp only [LinearMap.sub_apply, hψpu']
        ring
      rw [h1]
      exact hψqu'
    have hψpW' : ∀ v, ψp (W' v) = ψq v := by
      intro v
      have h1 : W' v = v + ((ψq - ψp) v) • u' := by
        simp [hW'def, LinearMap.smulRight_apply]
      rw [h1, map_add, map_smul, hψpu', smul_eq_mul, mul_one]
      simp only [LinearMap.sub_apply]
      ring
    -- the operator identity W ρ(p) W' = ρ(q)
    have hWPW : W * ρ.asAlgebraHom p * W' = ρ.asAlgebraHom q := by
      ext v
      simp only [Module.End.mul_apply]
      rw [(hPform (W' v)).1, map_smul, hWwp, hψpW', (hQform v).1]
    -- Burnside lifts
    obtain ⟨aW, haW⟩ := asAlgebraHom_surjective ρ W
    obtain ⟨aWi, haWi⟩ := asAlgebraHom_surjective ρ
      ((LinearEquiv.ofBijective W hWbij).symm.toLinearMap)
    obtain ⟨aW', haW'⟩ := asAlgebraHom_surjective ρ W'
    obtain ⟨aW'i, haW'i⟩ := asAlgebraHom_surjective ρ
      ((LinearEquiv.ofBijective W' hW'bij).symm.toLinearMap)
    have hWWinv : ∀ v, W (((LinearEquiv.ofBijective W hWbij).symm.toLinearMap) v) = v := by
      intro v
      have h1 := LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective W hWbij) v
      exact h1
    have hWiW : ∀ v, ((LinearEquiv.ofBijective W hWbij).symm.toLinearMap) (W v) = v := by
      intro v
      have h1 := LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective W hWbij) v
      exact h1
    have hW'W'inv : ∀ v, W' (((LinearEquiv.ofBijective W' hW'bij).symm.toLinearMap) v) = v := by
      intro v
      have h1 := LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective W' hW'bij) v
      exact h1
    have hW'iW' : ∀ v, ((LinearEquiv.ofBijective W' hW'bij).symm.toLinearMap) (W' v) = v := by
      intro v
      have h1 := LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective W' hW'bij) v
      exact h1
    -- block identities Ŵ Ŵ⁻¹ c = c etc. by detection
    have hprod : ∀ (x y : MonoidAlgebra ℂ G) (S T : V →ₗ[ℂ] V),
        ρ.asAlgebraHom x = S → ρ.asAlgebraHom y = T → (∀ v, S (T v) = v) →
        x * y * charProjInv ρ = charProjInv ρ := by
      intro x y S T hx hy hST
      have hz : x * y * charProjInv ρ - charProjInv ρ = 0 := by
        apply eq_zero_of_supported_and_asAlgebraHom_eq_zero (ρ := ρ)
        · rw [sub_mul]
          have e1 : (x * y * charProjInv ρ) * charProjInv ρ = x * y * charProjInv ρ := by
            calc (x * y * charProjInv ρ) * charProjInv ρ
                = x * y * (charProjInv ρ * charProjInv ρ) := by simp only [mul_assoc]
              _ = x * y * charProjInv ρ := by rw [hc_idem]
          rw [e1, hc_idem]
        · rw [map_sub, map_mul, map_mul, hx, hy, hρc]
          ext v
          simp [Module.End.mul_apply, hST v]
      exact sub_eq_zero.mp hz
    have hWWi : aW * aWi * charProjInv ρ = charProjInv ρ :=
      hprod aW aWi W _ haW haWi hWWinv
    have hWiW' : aWi * aW * charProjInv ρ = charProjInv ρ :=
      hprod aWi aW _ W haWi haW hWiW
    have hW'W'i : aW' * aW'i * charProjInv ρ = charProjInv ρ :=
      hprod aW' aW'i W' _ haW' haW'i hW'W'inv
    have hW'iW'' : aW'i * aW' * charProjInv ρ = charProjInv ρ :=
      hprod aW'i aW' _ W' haW'i haW' hW'iW'
    -- unit identities from a block identity x*y*c = c
    have hunit_pair : ∀ x y : MonoidAlgebra ℂ G,
        x * y * charProjInv ρ = charProjInv ρ →
        (x * charProjInv ρ + (1 - charProjInv ρ)) * (y * charProjInv ρ + (1 - charProjInv ρ)) = 1 := by
      intro x y hxy
      have hc1c : charProjInv ρ * (1 - charProjInv ρ) = 0 := by
        rw [mul_sub, mul_one, hc_idem, sub_self]
      have h1cc : (1 - charProjInv ρ) * charProjInv ρ = 0 := by
        rw [sub_mul, one_mul, hc_idem, sub_self]
      have h1c2 : (1 - charProjInv ρ) * (1 - charProjInv ρ) = 1 - charProjInv ρ := by
        rw [sub_mul, one_mul, mul_sub, mul_one, hc_idem]
        abel
      have hT1 : (x * charProjInv ρ) * (y * charProjInv ρ) = charProjInv ρ := by
        calc (x * charProjInv ρ) * (y * charProjInv ρ)
            = x * (charProjInv ρ * y) * charProjInv ρ := by simp only [mul_assoc]
          _ = x * (y * charProjInv ρ) * charProjInv ρ := by rw [← hc_cent y]
          _ = x * y * (charProjInv ρ * charProjInv ρ) := by simp only [mul_assoc]
          _ = x * y * charProjInv ρ := by rw [hc_idem]
          _ = charProjInv ρ := hxy
      have hT2 : (x * charProjInv ρ) * (1 - charProjInv ρ) = 0 := by
        calc (x * charProjInv ρ) * (1 - charProjInv ρ)
            = x * (charProjInv ρ * (1 - charProjInv ρ)) := by simp only [mul_assoc]
          _ = x * 0 := by rw [hc1c]
          _ = 0 := mul_zero x
      have hT3 : (1 - charProjInv ρ) * (y * charProjInv ρ) = 0 := by
        calc (1 - charProjInv ρ) * (y * charProjInv ρ)
            = (1 - charProjInv ρ) * (charProjInv ρ * y) := by rw [hc_cent y]
          _ = ((1 - charProjInv ρ) * charProjInv ρ) * y := by rw [mul_assoc]
          _ = 0 * y := by rw [h1cc]
          _ = 0 := zero_mul y
      rw [add_mul, mul_add, mul_add, hT1, hT2, hT3, h1c2]
      abel
    -- aW * p * aW' * c = q by detection
    have hmain1 : aW * p * aW' * charProjInv ρ = q := by
      have hz : aW * p * aW' * charProjInv ρ - q = 0 := by
        apply eq_zero_of_supported_and_asAlgebraHom_eq_zero (ρ := ρ)
        · rw [sub_mul]
          have e1 : (aW * p * aW' * charProjInv ρ) * charProjInv ρ =
              aW * p * aW' * charProjInv ρ := by
            calc (aW * p * aW' * charProjInv ρ) * charProjInv ρ
                = aW * p * aW' * (charProjInv ρ * charProjInv ρ) := by simp only [mul_assoc]
              _ = aW * p * aW' * charProjInv ρ := by rw [hc_idem]
          rw [e1, hqc]
        · have h1 : ρ.asAlgebraHom (aW * p * aW' * charProjInv ρ) = ρ.asAlgebraHom q := by
            rw [map_mul, map_mul, map_mul, haW, haW', hρc, show (LinearMap.id : V →ₗ[ℂ] V) = 1 from rfl, mul_one, hWPW]
          rw [map_sub, h1, sub_self]
      exact sub_eq_zero.mp hz
    have hmain : (aW * charProjInv ρ + (1 - charProjInv ρ)) * p *
        (aW' * charProjInv ρ + (1 - charProjInv ρ)) = q := by
      have hcp : charProjInv ρ * p = p := (hc_cent p).symm.trans hpc
      have hp1c : p * (1 - charProjInv ρ) = 0 := by rw [mul_sub, mul_one, hpc, sub_self]
      have h1cp : (1 - charProjInv ρ) * p = 0 := by rw [sub_mul, one_mul, hcp, sub_self]
      calc (aW * charProjInv ρ + (1 - charProjInv ρ)) * p *
            (aW' * charProjInv ρ + (1 - charProjInv ρ))
          = (aW * charProjInv ρ + (1 - charProjInv ρ)) * (p * (aW' * charProjInv ρ)) := by
            rw [mul_assoc, mul_add, hp1c, add_zero]
        _ = aW * p * aW' * charProjInv ρ := by
            rw [add_mul]
            have e2 : (1 - charProjInv ρ) * (p * (aW' * charProjInv ρ)) = 0 := by
              rw [← mul_assoc, h1cp, zero_mul]
            rw [e2, add_zero]
            calc (aW * charProjInv ρ) * (p * (aW' * charProjInv ρ))
                = aW * (charProjInv ρ * p) * aW' * charProjInv ρ := by simp only [mul_assoc]
              _ = aW * p * aW' * charProjInv ρ := by rw [hcp]
        _ = q := hmain1
    exact ⟨⟨aW * charProjInv ρ + (1 - charProjInv ρ),
          aWi * charProjInv ρ + (1 - charProjInv ρ),
          hunit_pair aW aWi hWWi, hunit_pair aWi aW hWiW'⟩,
        ⟨aW' * charProjInv ρ + (1 - charProjInv ρ),
          aW'i * charProjInv ρ + (1 - charProjInv ρ),
          hunit_pair aW' aW'i hW'W'i, hunit_pair aW'i aW' hW'iW''⟩,
        hmain⟩

/-- Assembly (v): every irred `ρ` is associated with exactly one minimal central
projection, namely `charProjInv ρ`. -/
theorem clause_v_exists_unique (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    [FiniteDimensional ℂ V] :
    ∃! c : MonoidAlgebra ℂ G, IsMinimalCentralProjection c ∧ AssociatedWith ρ c := by
  classical
  refine ⟨charProjInv ρ, ⟨isMinimalCentralProjection_charProjInv ρ, ?_⟩, ?_⟩
  · rw [AssociatedWith, asAlgebraHom_charProjInv_self_eq_id ρ]
    haveI : Nontrivial V := by
      haveI : IsSimpleModule ℂ[G] ρ.asModule :=
        (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
      exact IsSimpleModule.nontrivial ℂ[G] ρ.asModule
    intro hid
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have h1 := LinearMap.congr_fun hid w
    simp only [LinearMap.id_apply, LinearMap.zero_apply] at h1
    exact hw h1
  · intro c hc
    -- c minimal central, ρ(c) ≠ 0. Show c = charProjInv ρ by determination:
    -- ∀σ irred, σ(c) = σ(charProjInv ρ) as operators (both scalars ∈ {0,id}).
    obtain ⟨⟨hccent, hcidem⟩, hcne, hcmin⟩ := hc.1
    have hρc_ne : ρ.asAlgebraHom c ≠ 0 := hc.2
    -- dichotomy: c * charProjInv ρ = 0 or = c (minimal_central_mul_eq_zero_or)
    have hdich := minimal_central_mul_eq_zero_or c ⟨⟨hccent, hcidem⟩, hcne, hcmin⟩
      (charProjInv ρ) (charProjInv_central ρ) (charProjInv_idem ρ)
    have hne : c * charProjInv ρ ≠ 0 := by
      intro h0
      apply hρc_ne
      have h1 : ρ.asAlgebraHom (c * charProjInv ρ) = 0 := by rw [h0]; simp
      rw [map_mul, asAlgebraHom_charProjInv_self_eq_id ρ] at h1
      -- ρ(c) * id = 0 ⇒ ρ(c) = 0
      have h2 : ρ.asAlgebraHom c = 0 := by
        ext v
        have h3 := LinearMap.congr_fun h1 v
        simpa [Module.End.mul_apply] using h3
      exact h2
    have hcc : c * charProjInv ρ = c := by
      rcases hdich with h | h
      · exact absurd h hne
      · exact h
    -- Now determination: c and charProjInv ρ have same scalars everywhere.
    -- Both central idempotents; c*(1-charProjInv ρ) = 0 (from hcc, centrality:
    -- c*(1-q) = c - c*q = 0) and charProjInv ρ*(1-c): charProjInv ρ * c = c (same
    -- product, centrality of c) so q*(1-c) = q - c. Need q = c: also
    -- q*(1-c) is a central idempotent killed by every σ: σ(q(1-c)) =
    -- σ(q)σ(1-c); scalars: if σ(q)≠0 then σ≃ρ so σ(c)=id (associated_unique
    -- transport: σ(c)≠0 since σ≃ρ and ρ(c)≠0 via equiv_asAlgebraHom_ne_zero)
    -- so σ(1-c)=0; if σ(q)=0 then product 0. Hence q*(1-c)=0 by determination
    -- (eq_zero_of_forall_irred_apply_eq_zero'), so q = q*c = c.
    have hq1c : charProjInv ρ * (1 - c) = 0 := by
      apply eq_zero_of_forall_irred_apply_eq_zero'
      intro V' _ _ _ σ hσirr
      haveI : σ.IsIrreducible := hσirr
      rw [map_mul, map_sub, map_one]
      obtain ⟨d, hd, hd0⟩ := asAlgebraHom_central_idem_scalar σ hccent hcidem
      obtain ⟨e, he, heiff⟩ := asAlgebraHom_charProjInv_scalar σ ρ
      by_cases hσρ : Nonempty (Representation.Equiv ρ σ)
      · obtain ⟨e₀⟩ := hσρ
        have hσc_ne : σ.asAlgebraHom c ≠ 0 := equiv_asAlgebraHom_ne_zero e₀ hρc_ne
        -- σ(c) = d • id ≠ 0 ⇒ d ≠ 0 ⇒ d = 1 (idem scalar), so σ(1-c) = 0
        have hd1 : d = 1 := by
          rcases hd0 with h | h
          · rw [h, zero_smul] at hd
            exact absurd hd hσc_ne
          · exact h
        rw [hd, hd1, one_smul]
        have hsub : (1 : V' →ₗ[ℂ] V') - LinearMap.id = 0 := by ext v; simp
        rw [hsub, mul_zero]
      · haveI : IsEmpty (Representation.Equiv ρ σ) := ⟨fun e => hσρ ⟨e⟩⟩
        have he0 : e = 0 := by
          by_contra hne2
          exact hσρ (heiff.mp hne2)
        rw [he, he0, zero_smul, zero_mul]
    have hqc_eq : charProjInv ρ = c := by
      have h1 : charProjInv ρ * (1 - c) = charProjInv ρ - charProjInv ρ * c := by
        rw [mul_sub, mul_one]
      rw [hq1c] at h1
      have h2 : charProjInv ρ * c = c := by
        have hcent := hccent (charProjInv ρ)
        rw [hcent]
        exact hcc
      rw [h2] at h1
      exact sub_eq_zero.mp h1.symm
    exact hqc_eq.symm

/-- Assembly (vi) backward: `charProjection ρ` is minimal central (any irred ρ). -/
theorem clause_vi_backward (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    [FiniteDimensional ℂ V] :
    IsMinimalCentralProjection (charProjection ρ) :=
  isMinimalCentralProjection_charProjection ρ

/-- Assembly (vi) forward: a minimal central `c` equals `charProjection ρ` for
some irred `ρ`. Take `σ` associated to `c` (clause_iv_exists); then
`c = charProjInv σ` by determination (same argument as clause_v uniqueness),
and `charProjInv σ = charProjection σ.dual` with `σ.dual` irred. -/
theorem clause_vi_forward (c : MonoidAlgebra ℂ G) (hc : IsMinimalCentralProjection c) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ c = charProjection ρ := by
  classical
  obtain ⟨V₀, hV₁, hV₂, hV₃, σ, hσirr, hσc⟩ := clause_iv_exists c hc
  haveI : σ.IsIrreducible := hσirr
  haveI : FiniteDimensional ℂ V₀ := hV₃
  -- c = charProjInv σ: reuse the uniqueness half of clause_v with ρ := σ.
  -- (clause_v_exists_unique σ).unique applied to (charProjInv σ, proofs) and (c, hc, hσc)
  obtain ⟨c₀, hc₀, huniq⟩ := clause_v_exists_unique σ
  have hc_eq : c = c₀ := huniq c ⟨hc, hσc⟩
  have hc₀_eq : c₀ = charProjInv σ := by
    -- c₀ from clause_v is *defined* as charProjInv σ but obtain hides definitional eq;
    -- recover via uniqueness the other way: charProjInv σ satisfies the predicate.
    have hsat : IsMinimalCentralProjection (charProjInv σ) ∧ AssociatedWith σ (charProjInv σ) := by
      refine ⟨isMinimalCentralProjection_charProjInv σ, ?_⟩
      rw [AssociatedWith, asAlgebraHom_charProjInv_self_eq_id σ]
      haveI : Nontrivial V₀ := by
        haveI : IsSimpleModule ℂ[G] σ.asModule :=
          (Representation.irreducible_iff_isSimpleModule_asModule σ).mp inferInstance
        exact IsSimpleModule.nontrivial ℂ[G] σ.asModule
      intro hid
      obtain ⟨w, hw⟩ := exists_ne (0 : V₀)
      have h1 := LinearMap.congr_fun hid w
      simp only [LinearMap.id_apply, LinearMap.zero_apply] at h1
      exact hw h1
    exact (huniq (charProjInv σ) hsat).symm ▸ rfl
  have hdualirr : σ.dual.IsIrreducible := dual_isIrreducible σ
  refine ⟨Module.Dual ℂ V₀, inferInstance, inferInstance, inferInstance, σ.dual, hdualirr, ?_⟩
  rw [hc_eq, hc₀_eq, charProjInv_eq_charProjection_dual σ]



/-! ## THEOREM 1.6 SCOPING SKELETON (Round 12; DO NOT STAGE AS SOLUTION)
API statement (e3c66520, Open): `R g = blockDiagonal' (fun α => toMatrix' (σ α g) ⊗ₖ 1)`,
`A = adjoin ℂ (range R)`: (1.2) `↑A = range (fun X α => blockDiagonal' (X α ⊗ₖ 1))`;
(1.3) `↑(centralizer ℂ ↑A) = range (fun Y α => blockDiagonal' (1 ⊗ₖ Y α))`; double commutant.
PROVED below: (1.2) `⊆`, (1.3) `⊇` (easy algebraic inclusions).
Sorried hard steps: T1 (1.2 ⊇, per-block Burnside), T2 (1.3 ⊆, Schur),
T3 (double commutant). Exact missing lemmas named in their docstrings. -/

/-- `1 ⊗ₖ Y` commutes with a generator: pure Kronecker calculus. -/
theorem kronecker_one_commute_gen {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ))
    (Y : ∀ α, Matrix (Fin (mult α)) (Fin (mult α)) ℂ) (g : G) :
    Matrix.blockDiagonal' (fun α => LinearMap.toMatrix' (σ α g) ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ)) *
      Matrix.blockDiagonal' (fun α => (1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) ⊗ₖ Y α) =
    Matrix.blockDiagonal' (fun α => (1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) ⊗ₖ Y α) *
      Matrix.blockDiagonal' (fun α => LinearMap.toMatrix' (σ α g) ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ)) := by
  rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1
  funext α
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

/-- **PROVED (1.3 easy ⊇)**: `1 ⊗ₖ Y α` block matrices lie in the centralizer of `A`.
Pattern: `adjoin_induction` from generator commutation (probe16g). -/
theorem kronecker_one_mem_centralizer {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ))
    (Y : ∀ α, Matrix (Fin (mult α)) (Fin (mult α)) ℂ) :
    Matrix.blockDiagonal' (fun α => (1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) ⊗ₖ Y α) ∈
      Subalgebra.centralizer ℂ ((Algebra.adjoin ℂ (Set.range fun g => Matrix.blockDiagonal' fun α =>
        LinearMap.toMatrix' (σ α g) ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ))) : Set _) := by
  classical
  rw [Subalgebra.mem_centralizer_iff]
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨g, rfl⟩ := hy
    exact kronecker_one_commute_gen σ Y g
  | algebraMap r => simp [Algebra.commutes]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | mul x y _ _ hx hy =>
    calc x * y * Matrix.blockDiagonal' (fun α => (1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) ⊗ₖ Y α)
        = x * (Matrix.blockDiagonal' (fun α => (1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) ⊗ₖ Y α) * y) := by
          rw [mul_assoc, hy]
      _ = (x * Matrix.blockDiagonal' (fun α => (1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) ⊗ₖ Y α)) * y := by
          rw [mul_assoc]
      _ = Matrix.blockDiagonal' (fun α => (1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) ⊗ₖ Y α) * (x * y) := by
          rw [hx, mul_assoc]

/-- **PROVED (1.2 easy ⊆)**: `A ⊆ range (X α ⊗ₖ 1)`. -/
theorem le_range_kronecker_one {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ)) :
    ((Algebra.adjoin ℂ (Set.range fun g => Matrix.blockDiagonal' fun α =>
        LinearMap.toMatrix' (σ α g) ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ))) : Set _) ⊆
      Set.range fun X : ∀ α, Matrix (Fin (dim α)) (Fin (dim α)) ℂ =>
        Matrix.blockDiagonal' fun α => X α ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ) := by
  classical
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact ⟨fun α => LinearMap.toMatrix' (σ α g), rfl⟩
  | algebraMap r =>
    refine ⟨fun _ => algebraMap ℂ (Matrix _ _ ℂ) r, ?_⟩
    ext ⟨α, ⟨i, k⟩⟩ ⟨β, ⟨j, l⟩⟩
    by_cases hαβ : α = β
    · subst hαβ
      simp only []
      rw [Matrix.blockDiagonal'_apply_eq]
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
        Matrix.kronecker_apply]
      by_cases hk : k = l
      · subst hk
        by_cases hij : i = j <;> simp [hij]
      · simp [hk]
    · simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hαβ, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_apply, Matrix.one_apply]
      simp [show (⟨α, (i, k)⟩ : Σ α, Fin (dim α) × Fin (mult α)) ≠ ⟨β, (j, l)⟩ from fun h => hαβ (Sigma.mk.inj_iff.mp h).1]
  | add x y _ _ hx hy =>
    obtain ⟨X, rfl⟩ := hx
    obtain ⟨Y, rfl⟩ := hy
    refine ⟨X + Y, ?_⟩
    ext ⟨α, ⟨i, k⟩⟩ ⟨β, ⟨j, l⟩⟩
    by_cases hαβ : α = β
    · subst hαβ
      simp only [Matrix.blockDiagonal'_apply_eq, Matrix.kronecker_apply, Matrix.add_apply,
        Pi.add_apply]
      by_cases hk : k = l
      · subst hk; simp
      · simp [hk]
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hαβ]
  | mul x y _ _ hx hy =>
    obtain ⟨X, rfl⟩ := hx
    obtain ⟨Y, rfl⟩ := hy
    refine ⟨X * Y, ?_⟩
    simp only []
    rw [← Matrix.blockDiagonal'_mul]
    congr 1
    funext α
    show (X α * Y α) ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ) = _
    rw [← Matrix.mul_kronecker_mul]
    simp


section BlockOps
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}

noncomputable def W1blk (α : ι) (E : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) :
    Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ :=
  Matrix.blockDiagonal' (Function.update 0 α (E ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ)))

noncomputable def W2blk (α : ι) (E : Matrix (Fin (mult α)) (Fin (mult α)) ℂ) :
    Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ :=
  Matrix.blockDiagonal' (Function.update 0 α ((1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) ⊗ₖ E))

theorem W1Z {Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ}
    (α : ι) (i0 j0 : Fin (dim α)) (k : Fin (mult α)) (r : Σ α, Fin (dim α) × Fin (mult α)) :
    ((W1blk α (Matrix.single i0 j0 (1:ℂ)) * Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ)) ⟨α, (i0, k)⟩ r = Z ⟨α, (j0, k)⟩ r := by
  classical
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single ⟨α, (j0, k)⟩]
  · simp only [W1blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
      Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply]
    simp
  · intro s _ hs
    obtain ⟨γ, ⟨a, b⟩⟩ := s
    by_cases hγα : γ = α
    · subst hγα
      have hab : (a, b) ≠ (j0, k) := by
        intro h; apply hs
        have h2 : (⟨γ, (a, b)⟩ : Σ α, Fin (dim α) × Fin (mult α)) = ⟨γ, (j0, k)⟩ := by rw [h]
        exact h2
      simp only [W1blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
        Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases ha : a = j0
      · subst ha
        have hb : b ≠ k := fun h => hab (Prod.ext rfl h)
        simp [hb, Ne.symm hb]
      · simp [ha, Ne.symm ha]
    · simp only [W1blk]
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hγα)]
      simp
  · intro hmem; simp at hmem

theorem ZW1 {Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ}
    (α : ι) (i0 j0 : Fin (dim α)) (r : Σ α, Fin (dim α) × Fin (mult α)) (j' : Fin (dim α)) (l' : Fin (mult α)) :
    ((Z * W1blk α (Matrix.single i0 j0 (1:ℂ)) : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ)) r ⟨α, (j', l')⟩ =
      if j' = j0 then Z r ⟨α, (i0, l')⟩ else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hj : j' = j0
  · subst hj
    rw [if_pos rfl]
    rw [Finset.sum_eq_single ⟨α, (i0, l')⟩]
    · simp only [W1blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
        Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply]
      simp
    · intro s _ hs
      obtain ⟨γ, ⟨a, b⟩⟩ := s
      by_cases hγα : γ = α
      · subst hγα
        have hab : (a, b) ≠ (i0, l') := by
          intro h; apply hs
          have h2 : (⟨γ, (a, b)⟩ : Σ α, Fin (dim α) × Fin (mult α)) = ⟨γ, (i0, l')⟩ := by rw [h]
          exact h2
        simp only [W1blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
          Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply]
        by_cases ha : a = i0
        · subst ha
          have hb : b ≠ l' := fun h => hab (Prod.ext rfl h)
          simp [hb, Ne.symm hb]
        · simp [ha, Ne.symm ha]
      · simp only [W1blk]
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hγα]
        simp
    · intro hmem; simp at hmem
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro s _
    obtain ⟨γ, ⟨a, b⟩⟩ := s
    by_cases hγα : γ = α
    · subst hγα
      simp only [W1blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
        Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases ha : a = i0
      · subst ha; simp [hj, Ne.symm hj]
      · simp [ha, Ne.symm ha]
    · simp only [W1blk]
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hγα]
      simp

theorem W1Z_ne {Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ}
    (α β : ι) (hβα : β ≠ α) (E : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) (x : Fin (dim β) × Fin (mult β))
    (r : Σ α, Fin (dim α) × Fin (mult α)) :
    ((W1blk α E * Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ)) ⟨β, x⟩ r = 0 := by
  classical
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro s _
  obtain ⟨γ, ⟨a, b⟩⟩ := s
  by_cases hγβ : γ = β
  · subst hγβ
    simp only [W1blk, Matrix.blockDiagonal'_apply_eq]
    rw [Function.update_of_ne hβα]
    simp
  · simp only [W1blk]
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hγβ)]
    simp

theorem ZW1_ne {Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ}
    (α β : ι) (hβα : β ≠ α) (E : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) (r : Σ α, Fin (dim α) × Fin (mult α))
    (y : Fin (dim β) × Fin (mult β)) :
    ((Z * W1blk α E : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ)) r ⟨β, y⟩ = 0 := by
  classical
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro s _
  obtain ⟨γ, ⟨a, b⟩⟩ := s
  by_cases hγβ : γ = β
  · subst hγβ
    simp only [W1blk, Matrix.blockDiagonal'_apply_eq]
    rw [Function.update_of_ne hβα]
    simp
  · simp only [W1blk]
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hγβ]
    simp

theorem W2Z {Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ}
    (α : ι) (k0 l0 : Fin (mult α)) (i : Fin (dim α)) (r : Σ α, Fin (dim α) × Fin (mult α)) :
    ((W2blk α (Matrix.single k0 l0 (1:ℂ)) * Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ)) ⟨α, (i, k0)⟩ r = Z ⟨α, (i, l0)⟩ r := by
  classical
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single ⟨α, (i, l0)⟩]
  · simp only [W2blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
      Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply]
    simp
  · intro s _ hs
    obtain ⟨γ, ⟨a, b⟩⟩ := s
    by_cases hγα : γ = α
    · subst hγα
      have hab : (a, b) ≠ (i, l0) := by
        intro h; apply hs
        have h2 : (⟨γ, (a, b)⟩ : Σ α, Fin (dim α) × Fin (mult α)) = ⟨γ, (i, l0)⟩ := by rw [h]
        exact h2
      simp only [W2blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
        Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hb : b = l0
      · subst hb
        have ha : a ≠ i := fun h => hab (Prod.ext h rfl)
        simp [ha, Ne.symm ha]
      · simp [hb, Ne.symm hb]
    · simp only [W2blk]
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hγα)]
      simp
  · intro hmem; simp at hmem

theorem ZW2 {Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ}
    (α : ι) (k0 l0 : Fin (mult α)) (r : Σ α, Fin (dim α) × Fin (mult α)) (i' : Fin (dim α)) (l' : Fin (mult α)) :
    ((Z * W2blk α (Matrix.single k0 l0 (1:ℂ)) : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ)) r ⟨α, (i', l')⟩ =
      if l' = l0 then Z r ⟨α, (i', k0)⟩ else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hl : l' = l0
  · subst hl
    rw [if_pos rfl]
    rw [Finset.sum_eq_single ⟨α, (i', k0)⟩]
    · simp only [W2blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
        Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply]
      simp
    · intro s _ hs
      obtain ⟨γ, ⟨a, b⟩⟩ := s
      by_cases hγα : γ = α
      · subst hγα
        have hab : (a, b) ≠ (i', k0) := by
          intro h; apply hs
          have h2 : (⟨γ, (a, b)⟩ : Σ α, Fin (dim α) × Fin (mult α)) = ⟨γ, (i', k0)⟩ := by rw [h]
          exact h2
        simp only [W2blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
          Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply]
        by_cases ha : a = i'
        · subst ha
          have hb : b ≠ k0 := fun h => hab (Prod.ext rfl h)
          simp [hb, Ne.symm hb]
        · simp [ha, Ne.symm ha]
      · simp only [W2blk]
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hγα]
        simp
    · intro hmem; simp at hmem
  · rw [if_neg hl]
    apply Finset.sum_eq_zero
    intro s _
    obtain ⟨γ, ⟨a, b⟩⟩ := s
    by_cases hγα : γ = α
    · subst hγα
      simp only [W2blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
        Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hb : b = l0
      · subst hb; simp [hl, Ne.symm hl]
      · simp [show ¬(l0 = l') from fun h => hl h.symm]
    · simp only [W2blk]
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hγα]
      simp

theorem W2Z_ne {Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ}
    (α β : ι) (hβα : β ≠ α) (E : Matrix (Fin (mult α)) (Fin (mult α)) ℂ) (x : Fin (dim β) × Fin (mult β))
    (r : Σ α, Fin (dim α) × Fin (mult α)) :
    ((W2blk α E * Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ)) ⟨β, x⟩ r = 0 := by
  classical
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro s _
  obtain ⟨γ, ⟨a, b⟩⟩ := s
  by_cases hγβ : γ = β
  · subst hγβ
    simp only [W2blk, Matrix.blockDiagonal'_apply_eq]
    rw [Function.update_of_ne hβα]
    simp
  · simp only [W2blk]
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hγβ)]
    simp

theorem ZW2_ne {Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ}
    (α β : ι) (hβα : β ≠ α) (E : Matrix (Fin (mult α)) (Fin (mult α)) ℂ) (r : Σ α, Fin (dim α) × Fin (mult α))
    (y : Fin (dim β) × Fin (mult β)) :
    ((Z * W2blk α E : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ)) r ⟨β, y⟩ = 0 := by
  classical
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro s _
  obtain ⟨γ, ⟨a, b⟩⟩ := s
  by_cases hγβ : γ = β
  · subst hγβ
    simp only [W2blk, Matrix.blockDiagonal'_apply_eq]
    rw [Function.update_of_ne hβα]
    simp
  · simp only [W2blk]
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hγβ]
    simp


theorem eq_block_of_commute_W2full {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    {Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ}
    (hZ : ∀ (α : ι) (U : Matrix (Fin (mult α)) (Fin (mult α)) ℂ),
      ((W2blk α U * Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ)) =
        ((Z * W2blk α U : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ))) :
    ∃ X : ∀ α, Matrix (Fin (dim α)) (Fin (dim α)) ℂ,
      Z = Matrix.blockDiagonal' fun α =>
        X α ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ) := by
  classical
  have hoff : ∀ (α β : ι) (x : Fin (dim α) × Fin (mult α)) (y : Fin (dim β) × Fin (mult β)),
      α ≠ β → Z ⟨α, x⟩ ⟨β, y⟩ = 0 := by
    intro α β x y hαβ
    have hcomm := hZ α (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ)
    have h1 := congrFun (congrFun hcomm ⟨α, x⟩) ⟨β, y⟩
    have hWZ : ((W2blk α (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ) * Z : Matrix _ _ ℂ)) ⟨α, x⟩ ⟨β, y⟩ = Z ⟨α, x⟩ ⟨β, y⟩ := by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single ⟨α, x⟩]
      · simp only [W2blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
          Matrix.kronecker_apply, Matrix.one_apply]
        simp
      · intro s _ hs
        obtain ⟨γ, ⟨a, b⟩⟩ := s
        by_cases hγα : γ = α
        · subst hγα
          simp only [W2blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
            Matrix.kronecker_apply, Matrix.one_apply]
          by_cases h1 : a = x.1
          · subst h1
            have hb : b ≠ x.2 := fun h => hs (by
              obtain ⟨x1, x2⟩ := x
              simp only [] at h ⊢
              rw [h])
            simp [hb, Ne.symm hb]
          · simp [h1, Ne.symm h1]
        · simp only [W2blk]
          rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hγα)]
          simp
      · intro hmem; simp at hmem
    have hZW : ((Z * W2blk α (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ) : Matrix _ _ ℂ)) ⟨α, x⟩ ⟨β, y⟩ = 0 :=
      ZW2_ne α β (Ne.symm hαβ) _ ⟨α, x⟩ y
    rw [hWZ, hZW] at h1
    exact h1
  have hdiag : ∀ (α : ι) (i j : Fin (dim α)) (k l : Fin (mult α)),
      Z ⟨α, (i, k)⟩ ⟨α, (j, l)⟩ = if k = l then Z ⟨α, (i, k)⟩ ⟨α, (j, k)⟩ else 0 := by
    intro α i j k l
    by_cases hkl : k = l
    · subst hkl; simp
    · rw [if_neg hkl]
      have hcomm := hZ α (Matrix.single k l (1:ℂ))
      have h1 := congrFun (congrFun hcomm ⟨α, (i, k)⟩) ⟨α, (j, l)⟩
      have hWZ : ((W2blk α (Matrix.single k l (1:ℂ)) * Z : Matrix _ _ ℂ)) ⟨α, (i, k)⟩ ⟨α, (j, l)⟩ =
          Z ⟨α, (i, l)⟩ ⟨α, (j, l)⟩ := W2Z α k l i ⟨α, (j, l)⟩
      have hZW : ((Z * W2blk α (Matrix.single k l (1:ℂ)) : Matrix _ _ ℂ)) ⟨α, (i, k)⟩ ⟨α, (j, l)⟩ =
          Z ⟨α, (i, k)⟩ ⟨α, (j, k)⟩ := by
        have h := @ZW2 _ _ _ _ _ Z α k l ⟨α, (i, k)⟩ j l
        simpa using h
      rw [hWZ, hZW] at h1
      have hz2 : Z ⟨α, (i, k)⟩ ⟨α, (j, l)⟩ = 0 := by
        have hc := hZ α (Matrix.single k k (1:ℂ))
        have h2 := congrFun (congrFun hc ⟨α, (i, k)⟩) ⟨α, (j, l)⟩
        have hWZ2 : ((W2blk α (Matrix.single k k (1:ℂ)) * Z : Matrix _ _ ℂ)) ⟨α, (i, k)⟩ ⟨α, (j, l)⟩ =
            Z ⟨α, (i, k)⟩ ⟨α, (j, l)⟩ := W2Z α k k i ⟨α, (j, l)⟩
        have hZW2 : ((Z * W2blk α (Matrix.single k k (1:ℂ)) : Matrix _ _ ℂ)) ⟨α, (i, k)⟩ ⟨α, (j, l)⟩ = 0 := by
          have h := @ZW2 _ _ _ _ _ Z α k k ⟨α, (i, k)⟩ j l
          simpa [Ne.symm hkl] using h
        rw [hWZ2, hZW2] at h2
        exact h2
      exact hz2
  refine ⟨fun α => Matrix.of fun i j =>
    if h : Nonempty (Fin (mult α)) then Z ⟨α, (i, h.some)⟩ ⟨α, (j, h.some)⟩ else 0, ?_⟩
  ext ⟨α, ⟨i, k⟩⟩ ⟨β, ⟨j, l⟩⟩
  by_cases hαβ : α = β
  · subst hαβ
    rw [Matrix.blockDiagonal'_apply_eq]
    simp only [Matrix.kronecker_apply, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl
      by_cases hm : Nonempty (Fin (mult α))
      · have hc := hZ α (Matrix.single hm.some k (1:ℂ))
        have h2 := congrFun (congrFun hc ⟨α, (i, hm.some)⟩) ⟨α, (j, k)⟩
        have hWZ2 : ((W2blk α (Matrix.single hm.some k (1:ℂ)) * Z : Matrix _ _ ℂ)) ⟨α, (i, hm.some)⟩ ⟨α, (j, k)⟩ =
            Z ⟨α, (i, k)⟩ ⟨α, (j, k)⟩ := W2Z α hm.some k i ⟨α, (j, k)⟩
        have hZW2 : ((Z * W2blk α (Matrix.single hm.some k (1:ℂ)) : Matrix _ _ ℂ)) ⟨α, (i, hm.some)⟩ ⟨α, (j, k)⟩ =
            Z ⟨α, (i, hm.some)⟩ ⟨α, (j, hm.some)⟩ := by
          have h := @ZW2 _ _ _ _ _ Z α hm.some k ⟨α, (i, hm.some)⟩ j k
          simpa using h
        rw [hWZ2, hZW2] at h2
        simp only [Matrix.of_apply, dif_pos hm]
        simpa using h2
      · exfalso; exact hm ⟨k⟩
    · have hconst := hdiag α i j k l
      rw [if_neg hkl] at hconst
      rw [hconst]
      simp [hkl]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hαβ, hoff α β (i, k) (j, l) hαβ]

theorem eq_block_of_commute_W1full {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    {Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ}
    (hZ : ∀ (α : ι) (U : Matrix (Fin (dim α)) (Fin (dim α)) ℂ),
      ((W1blk α U * Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ)) =
        ((Z * W1blk α U : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ))) :
    ∃ Y : ∀ α, Matrix (Fin (mult α)) (Fin (mult α)) ℂ,
      Z = Matrix.blockDiagonal' fun α =>
        (1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) ⊗ₖ Y α := by
  classical
  have hoff : ∀ (α β : ι) (x : Fin (dim α) × Fin (mult α)) (y : Fin (dim β) × Fin (mult β)),
      α ≠ β → Z ⟨α, x⟩ ⟨β, y⟩ = 0 := by
    intro α β x y hαβ
    have hcomm := hZ α (1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ)
    have h1 := congrFun (congrFun hcomm ⟨α, x⟩) ⟨β, y⟩
    have hWZ1 : ((W1blk α (1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) * Z : Matrix _ _ ℂ)) ⟨α, x⟩ ⟨β, y⟩ = Z ⟨α, x⟩ ⟨β, y⟩ := by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single ⟨α, x⟩]
      · simp only [W1blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
          Matrix.kronecker_apply, Matrix.one_apply]
        simp
      · intro s _ hs
        obtain ⟨γ, ⟨a, b⟩⟩ := s
        by_cases hγα : γ = α
        · subst hγα
          simp only [W1blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
            Matrix.kronecker_apply, Matrix.one_apply]
          by_cases h1 : a = x.1
          · subst h1
            have hb : b ≠ x.2 := fun h => hs (by
              obtain ⟨x1, x2⟩ := x
              simp only [] at h ⊢
              rw [h])
            simp [hb, Ne.symm hb]
          · simp [h1, Ne.symm h1]
        · simp only [W1blk]
          rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hγα)]
          simp
      · intro hmem; simp at hmem
    have h2 : ((Z * W1blk α (1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) : Matrix _ _ ℂ)) ⟨α, x⟩ ⟨β, y⟩ = 0 :=
      ZW1_ne α β (Ne.symm hαβ) _ ⟨α, x⟩ y
    rw [hWZ1, h2] at h1
    exact h1
  have hdiag : ∀ (α : ι) (i j : Fin (dim α)) (k l : Fin (mult α)),
      Z ⟨α, (i, k)⟩ ⟨α, (j, l)⟩ = if i = j then Z ⟨α, (i, k)⟩ ⟨α, (i, l)⟩ else 0 := by
    intro α i j k l
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      have hcomm := hZ α (Matrix.single i j (1:ℂ))
      have h1 := congrFun (congrFun hcomm ⟨α, (i, k)⟩) ⟨α, (j, l)⟩
      have hWZ : ((W1blk α (Matrix.single i j (1:ℂ)) * Z : Matrix _ _ ℂ)) ⟨α, (i, k)⟩ ⟨α, (j, l)⟩ =
          Z ⟨α, (j, k)⟩ ⟨α, (j, l)⟩ := W1Z α i j k ⟨α, (j, l)⟩
      have hZW : ((Z * W1blk α (Matrix.single i j (1:ℂ)) : Matrix _ _ ℂ)) ⟨α, (i, k)⟩ ⟨α, (j, l)⟩ =
          Z ⟨α, (i, k)⟩ ⟨α, (i, l)⟩ := by
        have h := @ZW1 _ _ _ _ _ Z α i j ⟨α, (i, k)⟩ j l
        simpa using h
      rw [hWZ, hZW] at h1
      have hz2 : Z ⟨α, (i, k)⟩ ⟨α, (j, l)⟩ = 0 := by
        have hc := hZ α (Matrix.single i i (1:ℂ))
        have h2 := congrFun (congrFun hc ⟨α, (i, k)⟩) ⟨α, (j, l)⟩
        have hWZ2 : ((W1blk α (Matrix.single i i (1:ℂ)) * Z : Matrix _ _ ℂ)) ⟨α, (i, k)⟩ ⟨α, (j, l)⟩ =
            Z ⟨α, (i, k)⟩ ⟨α, (j, l)⟩ := W1Z α i i k ⟨α, (j, l)⟩
        have hZW2 : ((Z * W1blk α (Matrix.single i i (1:ℂ)) : Matrix _ _ ℂ)) ⟨α, (i, k)⟩ ⟨α, (j, l)⟩ = 0 := by
          have h := @ZW1 _ _ _ _ _ Z α i i ⟨α, (i, k)⟩ j l
          simpa [Ne.symm hij] using h
        rw [hWZ2, hZW2] at h2
        exact h2
      exact hz2
  refine ⟨fun α => Matrix.of fun k l =>
    if h : Nonempty (Fin (dim α)) then Z ⟨α, (h.some, k)⟩ ⟨α, (h.some, l)⟩ else 0, ?_⟩
  ext ⟨α, ⟨i, k⟩⟩ ⟨β, ⟨j, l⟩⟩
  by_cases hαβ : α = β
  · subst hαβ
    rw [Matrix.blockDiagonal'_apply_eq]
    simp only [Matrix.kronecker_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hm : Nonempty (Fin (dim α))
      · have hc := hZ α (Matrix.single hm.some i (1:ℂ))
        have h2 := congrFun (congrFun hc ⟨α, (hm.some, k)⟩) ⟨α, (i, l)⟩
        have hWZ2 : ((W1blk α (Matrix.single hm.some i (1:ℂ)) * Z : Matrix _ _ ℂ)) ⟨α, (hm.some, k)⟩ ⟨α, (i, l)⟩ =
            Z ⟨α, (i, k)⟩ ⟨α, (i, l)⟩ := W1Z α hm.some i k ⟨α, (i, l)⟩
        have hZW2 : ((Z * W1blk α (Matrix.single hm.some i (1:ℂ)) : Matrix _ _ ℂ)) ⟨α, (hm.some, k)⟩ ⟨α, (i, l)⟩ =
            Z ⟨α, (hm.some, k)⟩ ⟨α, (hm.some, l)⟩ := by
          have h := @ZW1 _ _ _ _ _ Z α hm.some i ⟨α, (hm.some, k)⟩ i l
          simpa using h
        rw [hWZ2, hZW2] at h2
        simp only [Matrix.of_apply, dif_pos hm]
        simpa using h2
      · exfalso; exact hm ⟨i⟩
    · have hconst := hdiag α i j k l
      rw [if_neg hij] at hconst
      rw [hconst]
      simp [hij]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hαβ, hoff α β (i, k) (j, l) hαβ]

end BlockOps

/-- Block-diagonal representation of a group-algebra element: adjoin membership. -/
noncomputable def Phi16 {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ)) (a : MonoidAlgebra ℂ G) :
    Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ :=
  Matrix.blockDiagonal' fun α => LinearMap.toMatrix' ((σ α).asAlgebraHom a) ⊗ₖ
    (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ)

theorem Phi16_of {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ)) (g : G) :
    Phi16 σ (MonoidAlgebra.of ℂ G g) =
    Matrix.blockDiagonal' fun α => LinearMap.toMatrix' (σ α g) ⊗ₖ
      (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ) := by
  classical
  unfold Phi16
  congr 1
  funext α
  rw [Representation.asAlgebraHom_of]

theorem Phi16_add {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ)) (a b : MonoidAlgebra ℂ G) :
    (Phi16 σ (a + b) : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ) = Phi16 σ a + Phi16 σ b := by
  classical
  unfold Phi16
  rw [← Matrix.blockDiagonal'_add]
  congr 1
  funext α
  simp [map_add, Matrix.add_kronecker]

theorem Phi16_smul {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ)) (c : ℂ) (a : MonoidAlgebra ℂ G) :
    (Phi16 σ (c • a) : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ) = c • Phi16 σ a := by
  classical
  unfold Phi16
  rw [← Matrix.blockDiagonal'_smul]
  congr 1
  funext α
  simp [map_smul, Matrix.smul_kronecker]

theorem Phi16_mem_adjoin {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ)) (a : MonoidAlgebra ℂ G) :
    Phi16 σ a ∈ Algebra.adjoin ℂ (Set.range fun g => Matrix.blockDiagonal' fun α =>
      LinearMap.toMatrix' (σ α g) ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ)) := by
  classical
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [Phi16_of]
    exact Algebra.subset_adjoin ⟨g, rfl⟩
  | add a b ha hb => rw [Phi16_add]; exact Subalgebra.add_mem _ ha hb
  | smul c a ha => rw [Phi16_smul]; exact Subalgebra.smul_mem _ ha c

/-- Singleton block `U ⊗ₖ 1` at `α` lies in `A` (Burnside lift glued by `charProjInv`). -/
theorem W1blk_mem {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ))
    (hirr : ∀ α, (σ α).IsIrreducible)
    (hineq : ∀ α β, α ≠ β → IsEmpty (Representation.Equiv (σ α) (σ β)))
    (α : ι) (U : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) :
    W1blk α U ∈ Algebra.adjoin ℂ (Set.range fun g => Matrix.blockDiagonal' fun γ =>
      LinearMap.toMatrix' (σ γ g) ⊗ₖ (1 : Matrix (Fin (mult γ)) (Fin (mult γ)) ℂ)) := by
  classical
  haveI : ∀ γ, (σ γ).IsIrreducible := hirr
  obtain ⟨a, ha⟩ := asAlgebraHom_surjective (σ α) (Matrix.toLin' U)
  have hm : Phi16 σ (a * charProjInv (σ α)) ∈ Algebra.adjoin ℂ (Set.range fun g => Matrix.blockDiagonal' fun γ =>
      LinearMap.toMatrix' (σ γ g) ⊗ₖ (1 : Matrix (Fin (mult γ)) (Fin (mult γ)) ℂ)) :=
    Phi16_mem_adjoin σ (a * charProjInv (σ α))
  have hPhi : (Phi16 σ (a * charProjInv (σ α)) : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ) =
      (W1blk α U : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ) := by
    classical
    ext ⟨γ, ⟨x, y⟩⟩ ⟨δ, ⟨u, v⟩⟩
    by_cases hγδ : γ = δ
    · subst hγδ
      by_cases hγα : γ = α
      · subst hγα
        simp only [Phi16, Matrix.blockDiagonal'_apply_eq, W1blk, Function.update_self]
        rw [map_mul, ha, asAlgebraHom_charProjInv_self_eq_id]
        by_cases hyv : y = v
        · subst hyv
          simp [Matrix.kronecker_apply, LinearMap.toMatrix'_toLin']
        · simp [Matrix.kronecker_apply, hyv]
      · simp only [Phi16, Matrix.blockDiagonal'_apply_eq, W1blk]
        rw [Function.update_of_ne hγα]
        simp only [Pi.zero_apply]
        obtain ⟨c2, hc2, hc2iff⟩ := asAlgebraHom_charProjInv_scalar (σ γ) (σ α)
        have hc20 : c2 = 0 := by
          by_contra hne
          have hnon : Nonempty (Representation.Equiv (σ α) (σ γ)) := hc2iff.mp hne
          obtain ⟨e⟩ := hnon
          have hempty : IsEmpty (Representation.Equiv (σ α) (σ γ)) := hineq α γ (Ne.symm hγα)
          exact hempty.false e
        rw [map_mul, hc2, hc20]
        simp [Matrix.kronecker_apply]
    · simp only [Phi16, Matrix.blockDiagonal'_apply_ne _ _ _ hγδ]
      rw [W1blk, Matrix.blockDiagonal'_apply_ne _ _ _ hγδ]
  rw [hPhi] at hm
  exact hm

/-- **T1 ((1.2) ⊇)**: every `X α ⊗ₖ 1` block diagonal lies in `A`. -/
theorem mem_adjoin_of_blockKronecker {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ))
    (hirr : ∀ α, (σ α).IsIrreducible)
    (hineq : ∀ α β, α ≠ β → IsEmpty (Representation.Equiv (σ α) (σ β)))
    (X : ∀ α, Matrix (Fin (dim α)) (Fin (dim α)) ℂ) :
    Matrix.blockDiagonal' (fun α => X α ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ)) ∈
      Algebra.adjoin ℂ (Set.range fun g => Matrix.blockDiagonal' fun α =>
        LinearMap.toMatrix' (σ α g) ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ)) := by
  classical
  have hsum : Matrix.blockDiagonal' (fun α => X α ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ)) =
      ∑ α, W1blk α (X α) := by
    ext ⟨γ, ⟨x, y⟩⟩ ⟨δ, ⟨u, v⟩⟩
    by_cases hγδ : γ = δ
    · subst hγδ
      simp only [Matrix.sum_apply, Matrix.blockDiagonal'_apply_eq]
      rw [Finset.sum_eq_single γ]
      · simp [W1blk, Matrix.blockDiagonal'_apply_eq, Function.update_self, Matrix.kronecker_apply]
      · intro β _ hβγ
        simp [W1blk, Matrix.blockDiagonal'_apply_eq, Function.update_of_ne (Ne.symm hβγ)]
      · intro hmem; simp at hmem
    · simp only [Matrix.sum_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hγδ]
      symm
      apply Finset.sum_eq_zero
      intro β _
      by_cases hβγ : β = γ
      · subst hβγ
        simp only [W1blk]
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hγδ]
      · simp only [W1blk]
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hγδ]
  rw [hsum]
  exact Subalgebra.sum_mem _ fun α _ => W1blk_mem σ hirr hineq α (X α)

/-- **T2 ((1.3) ⊆)**: centralizer elements are `1 ⊗ₖ Y`. -/
theorem mem_centralizer_eq_blockKronecker {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ))
    (hirr : ∀ α, (σ α).IsIrreducible)
    (hineq : ∀ α β, α ≠ β → IsEmpty (Representation.Equiv (σ α) (σ β)))
    (Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ)
    (hZ : Z ∈ Subalgebra.centralizer ℂ ((Algebra.adjoin ℂ (Set.range fun g => Matrix.blockDiagonal' fun α =>
        LinearMap.toMatrix' (σ α g) ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ))) : Set _)) :
    ∃ Y : ∀ α, Matrix (Fin (mult α)) (Fin (mult α)) ℂ,
      Z = Matrix.blockDiagonal' fun α =>
        (1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) ⊗ₖ Y α := by
  classical
  rw [Subalgebra.mem_centralizer_iff] at hZ
  exact eq_block_of_commute_W1full (fun α U => hZ _ (W1blk_mem σ hirr hineq α U))

/-- Singleton block `1 ⊗ₖ U` at `α` lies in the centralizer of `A`. -/
theorem W2blk_mem_centralizer {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ))
    (α : ι) (U : Matrix (Fin (mult α)) (Fin (mult α)) ℂ) :
    (W2blk α U : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ) ∈ Subalgebra.centralizer ℂ ((Algebra.adjoin ℂ (Set.range fun g => Matrix.blockDiagonal' fun γ =>
      LinearMap.toMatrix' (σ γ g) ⊗ₖ (1 : Matrix (Fin (mult γ)) (Fin (mult γ)) ℂ))) : Set _) := by
  classical
  set Y : ∀ γ, Matrix (Fin (mult γ)) (Fin (mult γ)) ℂ := fun γ => if h : γ = α then h ▸ U else 0 with hYdef
  have hEq : W2blk α U = Matrix.blockDiagonal' (fun γ => (1 : Matrix (Fin (dim γ)) (Fin (dim γ)) ℂ) ⊗ₖ Y γ) := by
    ext ⟨γ, ⟨x, y⟩⟩ ⟨δ, ⟨u, v⟩⟩
    by_cases hγδ : γ = δ
    · subst hγδ
      by_cases hγα : γ = α
      · subst hγα
        simp only [W2blk, Matrix.blockDiagonal'_apply_eq, Function.update_self,
          Matrix.kronecker_apply, Matrix.one_apply]
        simp [hYdef]
      · simp only [W2blk, Matrix.blockDiagonal'_apply_eq, Function.update_of_ne (Ne.symm hγα),
          Matrix.kronecker_apply, Matrix.one_apply]
        simp [hYdef, hγα]
    · simp only [W2blk, Matrix.blockDiagonal'_apply_ne _ _ _ hγδ,
        Matrix.blockDiagonal'_apply_ne _ _ _ hγδ]
  rw [hEq]
  exact kronecker_one_mem_centralizer σ Y

/-- Mirror: elements commuting with all `W2blk` (hence in `B'`) are `X ⊗ₖ 1`. -/
theorem mem_centralizer2_eq_blockKronecker {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dim mult : ι → ℕ}
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ))
    (hirr : ∀ α, (σ α).IsIrreducible)
    (hineq : ∀ α β, α ≠ β → IsEmpty (Representation.Equiv (σ α) (σ β)))
    (Z : Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ)
    (hZ : Z ∈ Subalgebra.centralizer ℂ (SetLike.coe (Subalgebra.centralizer ℂ
      (SetLike.coe (Algebra.adjoin ℂ (Set.range fun g => Matrix.blockDiagonal' fun α =>
        LinearMap.toMatrix' (σ α g) ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ))))))) :
    ∃ X : ∀ α, Matrix (Fin (dim α)) (Fin (dim α)) ℂ,
      Z = Matrix.blockDiagonal' fun α => X α ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ) := by
  classical
  rw [Subalgebra.mem_centralizer_iff] at hZ
  exact eq_block_of_commute_W2full (fun α U => hZ _ (W2blk_mem_centralizer σ α U))

/-- **THEOREM 1.6** (verbatim API statement). -/
theorem theorem_1_6 (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (ι : Type) [Fintype ι] [DecidableEq ι] (dim mult : ι → ℕ)
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ))
    (hirr : ∀ α, (σ α).IsIrreducible)
    (hineq : ∀ α β, α ≠ β → IsEmpty (Representation.Equiv (σ α) (σ β))) :
    let R : G → Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ :=
      fun g => Matrix.blockDiagonal' fun α =>
        LinearMap.toMatrix' (σ α g) ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ)
    let A := Algebra.adjoin ℂ (Set.range R)
    ((A : Set _) = Set.range fun X : ∀ α, Matrix (Fin (dim α)) (Fin (dim α)) ℂ =>
        Matrix.blockDiagonal' fun α => X α ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ)) ∧
    (SetLike.coe (Subalgebra.centralizer ℂ (A : Set _)) =
        Set.range fun Y : ∀ α, Matrix (Fin (mult α)) (Fin (mult α)) ℂ =>
          Matrix.blockDiagonal' fun α => (1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) ⊗ₖ Y α) ∧
    Subalgebra.centralizer ℂ (SetLike.coe (Subalgebra.centralizer ℂ (A : Set _))) = A := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · exact le_range_kronecker_one σ
    · rintro _ ⟨X, rfl⟩
      exact mem_adjoin_of_blockKronecker σ hirr hineq X
  · apply Set.Subset.antisymm
    · intro Z hZ
      obtain ⟨Y, hY⟩ := mem_centralizer_eq_blockKronecker σ hirr hineq Z hZ
      exact ⟨Y, hY.symm⟩
    · rintro _ ⟨Y, rfl⟩
      exact kronecker_one_mem_centralizer σ Y
  · apply le_antisymm
    · intro Z hZ
      obtain ⟨X, hX⟩ := mem_centralizer2_eq_blockKronecker σ hirr hineq Z hZ
      rw [hX]
      exact mem_adjoin_of_blockKronecker σ hirr hineq X
    · exact Subalgebra.le_centralizer_centralizer ℂ

end BipartiteQS.SchurWeyl

open scoped Kronecker

theorem solution (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (ι : Type) [Fintype ι] [DecidableEq ι] (dim mult : ι → ℕ)
    (σ : ∀ α : ι, Representation ℂ G (Fin (dim α) → ℂ))
    (hirr : ∀ α, (σ α).IsIrreducible)
    (hineq : ∀ α β, α ≠ β → IsEmpty (Representation.Equiv (σ α) (σ β))) :
    let R : G → Matrix (Σ α, Fin (dim α) × Fin (mult α)) (Σ α, Fin (dim α) × Fin (mult α)) ℂ :=
      fun g => Matrix.blockDiagonal' fun α =>
        LinearMap.toMatrix' (σ α g) ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ)
    let A := Algebra.adjoin ℂ (Set.range R)
    ((A : Set _) = Set.range fun X : ∀ α, Matrix (Fin (dim α)) (Fin (dim α)) ℂ =>
        Matrix.blockDiagonal' fun α => X α ⊗ₖ (1 : Matrix (Fin (mult α)) (Fin (mult α)) ℂ)) ∧
    (SetLike.coe (Subalgebra.centralizer ℂ (A : Set _)) =
        Set.range fun Y : ∀ α, Matrix (Fin (mult α)) (Fin (mult α)) ℂ =>
          Matrix.blockDiagonal' fun α => (1 : Matrix (Fin (dim α)) (Fin (dim α)) ℂ) ⊗ₖ Y α) ∧
    Subalgebra.centralizer ℂ (SetLike.coe (Subalgebra.centralizer ℂ (A : Set _))) = A :=
  BipartiteQS.SchurWeyl.theorem_1_6 G ι dim mult σ hirr hineq
