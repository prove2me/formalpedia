-- Prove2me | solution 1 for TransvCZAlmostGood.proposition_3_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:07:40.436208+00:00
-- url     : https://prove2.me/submissions/12520935-f7c4-4dd6-9b57-4bff1f992c01

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision

open TransvCZAlmostGood
open Classical


namespace A4Sh

variable {X : Type} [PartialOrder X] [Fintype X] [CellPoset X] {K : Type} [Field K]

lemma bdry_apply (x : X → K) (τ : X) :
    bdry K x τ = ∑ σ ∈ Finset.univ.filter (fun σ => TransvCZAlmostGood.Joined τ σ), x σ := rfl

lemma bdry_single (ρ : X) :
    bdry K (Pi.single ρ (1 : K)) =
      ∑ ρ' ∈ Finset.univ.filter (fun ρ' => TransvCZAlmostGood.Joined ρ' ρ), Pi.single ρ' (1 : K) := by
  funext ρ'
  rw [bdry_apply, Finset.sum_apply]
  simp only [Pi.single_apply]
  rw [Finset.sum_ite_eq' , Finset.sum_ite_eq]
  simp

/-- The scalar chain-map identity for the matrix coefficients. -/
lemma scalar_id {A : (SD X → K) →ₗ[K] (X → K)} (hA : IsApproxInverse A) (ρ : SD X) (σ : X) :
    ∑ τ ∈ Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined σ τ), Acoef A ρ τ =
      ∑ ρ' ∈ Finset.univ.filter (fun ρ' => TransvCZAlmostGood.Joined ρ' ρ), Acoef A ρ' σ := by
  have h := congrArg (fun L => L (Pi.single ρ (1 : K)) σ) hA.chain_map
  simp only [LinearMap.comp_apply] at h
  rw [bdry_apply, bdry_single, map_sum, Finset.sum_apply] at h
  exact h

end A4Sh


open A4Sh in
theorem solution {X : Type} [PartialOrder X] [Fintype X] [CellPoset X]
    (hX : IsRegularCellPoset X) {K : Type} [Field K] [Fintype K] [CharP K 2]
    (A : (SD X → K) →ₗ[K] (X → K)) (hA : IsApproxInverse A) (F : PSheaf K X) :
    boundary F ∘ₗ sheafApprox A F = sheafApprox A F ∘ₗ boundary (sdSheaf F) := by
  apply LinearMap.ext
  intro x
  funext σ
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, boundary, sheafApprox, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.pi_apply, LinearMap.sum_apply]
  -- the common factor
  let g : SD X → K := fun ρ => if h : σ ≤ carrier ρ then x ρ (F.map h f) else 0
  have hcar : ∀ (ρ : SD X) (τ : X), Acoef A ρ τ ≠ 0 → τ ≤ carrier ρ := fun ρ τ h =>
    (hA.carrier_cond ρ τ h).1
  -- left side
  have hL : ∀ (τ : {τ : X // TransvCZAlmostGood.Joined σ τ}) (ρ : SD X),
      ((F.map τ.2.1.le).dualMap ((if h : (τ : X) ≤ carrier ρ then
          Acoef A ρ τ • (F.map h).dualMap ∘ₗ LinearMap.proj ρ else 0) x)) f =
        Acoef A ρ τ * g ρ := by
    intro τ ρ
    by_cases h : (τ : X) ≤ carrier ρ
    · rw [dif_pos h]
      have h' : σ ≤ carrier ρ := τ.2.1.le.trans h
      have key : (F.map h) ((F.map τ.2.1.le) f) = (F.map h') f := by
        rw [← LinearMap.comp_apply, ← F.map_comp]
      show Acoef A ρ τ * (x ρ) ((F.map h) ((F.map τ.2.1.le) f)) = Acoef A ρ τ * g ρ
      rw [key]
      simp only [g, dif_pos h']
    · rw [dif_neg h]
      have h0 : Acoef A ρ τ = 0 := by
        by_contra hne; exact h (hcar ρ τ hne)
      rw [h0, zero_mul]
      simp
  have hLHS : ∀ τ : {τ : X // TransvCZAlmostGood.Joined σ τ}, ((F.map τ.2.1.le).dualMap (∑ ρ,
      (if h : (τ : X) ≤ carrier ρ then Acoef A ρ τ • (F.map h).dualMap ∘ₗ LinearMap.proj ρ
        else 0) x)) f = ∑ ρ, Acoef A ρ τ * g ρ := by
    intro τ
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun ρ _ => hL τ ρ)
  -- right side
  have hterm : ∀ (ρ' ρ : SD X) (hle : ρ' ≤ ρ) (h : σ ≤ carrier ρ'),
      (((sdSheaf F).map hle).dualMap (x ρ)) ((F.map h) f) = g ρ := by
    intro ρ' ρ hle h
    have h' : σ ≤ carrier ρ := h.trans (carrier_monotone hle)
    have key : (F.map (carrier_monotone hle)) ((F.map h) f) = (F.map h') f := by
      rw [← LinearMap.comp_apply, ← F.map_comp]
    show (x ρ) ((F.map (carrier_monotone hle)) ((F.map h) f)) = g ρ
    rw [key]
    simp only [g, dif_pos h']
  have hR : ∀ ρ' : SD X,
      ((if h : σ ≤ carrier ρ' then Acoef A ρ' σ • (F.map h).dualMap ∘ₗ LinearMap.proj ρ' else 0)
          (fun ρ'' => ∑ τ : {τ : SD X // TransvCZAlmostGood.Joined ρ'' τ},
            ((sdSheaf F).map τ.2.1.le).dualMap (x τ))) f =
        Acoef A ρ' σ * ∑ ρ ∈ Finset.univ.filter (fun ρ => TransvCZAlmostGood.Joined ρ' ρ), g ρ := by
    intro ρ'
    by_cases h : σ ≤ carrier ρ'
    · rw [dif_pos h]
      have hfst : ((Acoef A ρ' σ • (F.map h).dualMap ∘ₗ LinearMap.proj ρ')
          (fun ρ'' => ∑ τ : {τ : SD X // TransvCZAlmostGood.Joined ρ'' τ},
            ((sdSheaf F).map τ.2.1.le).dualMap (x τ))) f =
          Acoef A ρ' σ * (∑ τ : {τ : SD X // TransvCZAlmostGood.Joined ρ' τ},
            ((sdSheaf F).map τ.2.1.le).dualMap (x τ)) ((F.map h) f) := rfl
      rw [hfst]
      congr 1
      refine (LinearMap.sum_apply _ _ _).trans ?_
      have hconv : ∑ ρ ∈ Finset.univ.filter (fun ρ => TransvCZAlmostGood.Joined ρ' ρ), g ρ =
          ∑ τ : {τ : SD X // TransvCZAlmostGood.Joined ρ' τ}, g τ :=
        Finset.sum_subtype _ (fun ρ => by simp) g
      refine Eq.trans ?_ hconv.symm
      exact Fintype.sum_equiv (Equiv.refl _) _ _ (fun τ => hterm ρ' τ _ h)
    · rw [dif_neg h]
      have h0 : Acoef A ρ' σ = 0 := by
        by_contra hne; exact h (hcar ρ' σ hne)
      rw [h0, zero_mul]
      simp
  rw [Finset.sum_congr rfl (fun τ _ => hLHS τ), Finset.sum_congr rfl (fun ρ' _ => hR ρ')]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined σ τ)) (fun τ => by simp)
    (fun τ => ∑ ρ, Acoef A ρ τ * g ρ)]
  have e1 : ∑ τ ∈ Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined σ τ), ∑ ρ, Acoef A ρ τ * g ρ =
      ∑ ρ, (∑ ρ' ∈ Finset.univ.filter (fun ρ' => TransvCZAlmostGood.Joined ρ' ρ), Acoef A ρ' σ) * g ρ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    rw [← Finset.sum_mul, scalar_id hA ρ σ]
  have e2 : ∑ ρ', Acoef A ρ' σ * ∑ ρ ∈ Finset.univ.filter (fun ρ => TransvCZAlmostGood.Joined ρ' ρ), g ρ =
      ∑ ρ, (∑ ρ' ∈ Finset.univ.filter (fun ρ' => TransvCZAlmostGood.Joined ρ' ρ), Acoef A ρ' σ) * g ρ := by
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ρ _ => Finset.sum_congr rfl (fun ρ' _ => ?_))
    split_ifs <;> simp
  rw [e1, e2]
