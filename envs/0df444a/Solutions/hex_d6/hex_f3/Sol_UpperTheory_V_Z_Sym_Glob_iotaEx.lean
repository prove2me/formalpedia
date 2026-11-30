-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.iotaEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:24:00.37313+00:00
-- url     : https://prove2.me/submissions/8e438b7d-7493-4594-9506-b597ecf9cd91

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_97.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_IotaEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
section Int
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
private theorem int_qa {p q : K} (hp : p ∈ (algebraMap O K).range) (hq : q ∈ (algebraMap O K).range)
    {x : QuadraticAlgebra K p q} (h1 : x.re ∈ (algebraMap O K).range) (h2 : x.im ∈ (algebraMap O K).range) :
    IsIntegral O x := by
  obtain ⟨p0, rfl⟩ := hp
  obtain ⟨q0, rfl⟩ := hq
  obtain ⟨r0, hr⟩ := h1
  obtain ⟨i0, hi⟩ := h2
  have hw : IsIntegral O (QuadraticAlgebra.omega : QuadraticAlgebra K (algebraMap O K p0) (algebraMap O K q0)) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C q0 * Polynomial.X - Polynomial.C p0, ?_, ?_⟩
    · monicity!
    · rw [← Polynomial.aeval_def]
      simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap,
        IsScalarTower.algebraMap_apply O K (QuadraticAlgebra K _ _) p0,
        IsScalarTower.algebraMap_apply O K (QuadraticAlgebra K _ _) q0]
      ring
  have hx : x = algebraMap O _ r0 + algebraMap O _ i0 * QuadraticAlgebra.omega := by
    ext <;> simp [IsScalarTower.algebraMap_apply O K (QuadraticAlgebra K _ _), hr, hi]
  rw [hx]
  exact (isIntegral_algebraMap).add ((isIntegral_algebraMap).mul hw)
end Int
section Closure
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
private theorem gl_int (M : GL (Fin 2) A) (h1 : ∀ i j, IsIntegral R ((M : Matrix (Fin 2) (Fin 2) A) i j))
    (h2 : ∀ i j, IsIntegral R (((M⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) i j)) :
    M ∈ (GeneralLinearGroup.map ((integralClosure R A).val : integralClosure R A →+* A)).range := by
  let f : integralClosure R A →+* A := (integralClosure R A).val
  have hf : Function.Injective f := Subtype.val_injective
  let N : Matrix (Fin 2) (Fin 2) (integralClosure R A) := fun i j => ⟨_, h1 i j⟩
  let N' : Matrix (Fin 2) (Fin 2) (integralClosure R A) := fun i j => ⟨_, h2 i j⟩
  have eN : N.map f = (M : Matrix (Fin 2) (Fin 2) A) := by
    ext i j
    rfl
  have eN' : N'.map f = ((M⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) := by
    ext i j
    rfl
  have e1 : N * N' = 1 := by
    apply Matrix.map_injective hf
    show (N * N').map f = (1 : Matrix (Fin 2) (Fin 2) _).map f
    rw [Matrix.map_mul, eN, eN', Matrix.map_one f (map_zero f) (map_one f)]
    exact M.mul_inv
  have e2 : N' * N = 1 := by
    apply Matrix.map_injective hf
    show (N' * N).map f = (1 : Matrix (Fin 2) (Fin 2) _).map f
    rw [Matrix.map_mul, eN, eN', Matrix.map_one f (map_zero f) (map_one f)]
    exact M.inv_mul
  refine ⟨⟨N, N', e1, e2⟩, ?_⟩
  ext i j
  rfl
private theorem unit_int (z : Aˣ) (h1 : IsIntegral R (z : A)) (h2 : IsIntegral R ((z⁻¹ : Aˣ) : A)) :
    z ∈ (Units.map ((integralClosure R A).val : integralClosure R A →* A)).range :=
  ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩, Units.ext rfl⟩
end Closure
section Maps
variable {K K' : Type} [Field K] [Field K'] (f : K →+* K') (Δ : K)
end Maps
section Places
variable {F : Type} [Field F] [NumberField F]
private theorem ae_int (x : F) : ∀ᶠ v : Pl F in Filter.cofinite, cv v x ∈ (algebraMap (Ov v) (Kv v)).range := by
  have h := (FiniteAdeleRing.algebraMap (𝓞 F) F x).2
  filter_upwards [h] with v hv
  exact ⟨⟨_, hv⟩, rfl⟩
private theorem ae_lsq (Δ : F) (x : Lsq F Δ) : ∀ᶠ v : Pl F in Filter.cofinite, IsIntegral (Ov v) (lmap (cv v) Δ x) := by
  filter_upwards [ae_int Δ, ae_int x.re, ae_int x.im] with v h0 h1 h2
  exact int_qa (x := lmap (cv v) Δ x) h0 (algebraMap (Ov v) (Kv v)).range.zero_mem h1 h2
private theorem ae_et (τ : F) (x : Etau F τ) : ∀ᶠ v : Pl F in Filter.cofinite, IsIntegral (Ov v) (emap (cv v) τ x) := by
  filter_upwards [ae_int τ, ae_int x.re, ae_int x.im] with v h0 h1 h2
  have hm : cv v (-1 : F) ∈ (algebraMap (Ov v) (Kv v)).range := by
    rw [map_neg, map_one]
    exact (algebraMap (Ov v) (Kv v)).range.neg_mem (algebraMap (Ov v) (Kv v)).range.one_mem
  have e : cv v (-1 : F) = -1 := by simp
  exact int_qa (x := emap (cv v) τ x) (e ▸ hm) h0 h1 h2
private theorem ae_U (Δ : F) (g : U3 Δ) : ∀ᶠ v : Pl F in Filter.cofinite, mapU (cv v) Δ g ∈ KU (Ov v) (cv v Δ) := by
  have hall : ∀ᶠ v : Pl F in Filter.cofinite, ∀ i j : Fin 3,
      IsIntegral (Ov v) (lmap (cv v) Δ ((g : Matrix (Fin 3) (Fin 3) (Lsq F Δ)) i j)) ∧
      IsIntegral (Ov v) (lmap (cv v) Δ (star ((g : Matrix (Fin 3) (Fin 3) (Lsq F Δ)) i j))) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      (ae_lsq Δ _).and (ae_lsq Δ _)
  filter_upwards [hall] with v hv
  intro i j
  refine ⟨(hv i j).1, ?_⟩
  change IsIntegral (Ov v) (star (lmap (cv v) Δ ((g : Matrix (Fin 3) (Fin 3) (Lsq F Δ)) i j)))
  rw [← lmap_star]
  exact (hv i j).2
private theorem ae_D (Δ : F) (g : DX Δ) : ∀ᶠ v : Pl F in Filter.cofinite, mapD (cv v) Δ g ∈ KD (cv v Δ) (Ov v) := by
  have hall : ∀ᶠ v : Pl F in Filter.cofinite, ∀ i j : Fin 2,
      IsIntegral (Ov v) (lmap (cv v) Δ (((g.1 : GL (Fin 2) (Lsq F Δ)) : Matrix (Fin 2) (Fin 2) (Lsq F Δ)) i j)) ∧
      IsIntegral (Ov v) (lmap (cv v) Δ ((((g.1)⁻¹ : GL (Fin 2) (Lsq F Δ)) : Matrix (Fin 2) (Fin 2) (Lsq F Δ)) i j)) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      (ae_lsq Δ _).and (ae_lsq Δ _)
  filter_upwards [hall] with v hv
  rw [KD, Subgroup.mem_subgroupOf]
  have e1 : ((mapD (cv v) Δ g : DX (cv v Δ)) : GL (Fin 2) (Lsq (Kv v) (cv v Δ))) =
      GeneralLinearGroup.map (lmap (cv v) Δ) g.1 := rfl
  rw [e1]
  apply gl_int
  · intro i j
    exact (hv i j).1
  · intro i j
    rw [← map_inv]
    exact (hv i j).2
private theorem ae_E (τ : F) (z : (Etau F τ)ˣ) : ∀ᶠ v : Pl F in Filter.cofinite,
    Units.map (emap (cv v) τ : Etau F τ →* Etau (Kv v) (cv v τ)) z ∈ Cu (Ov v) (cv v τ) := by
  filter_upwards [ae_et τ (z : Etau F τ), ae_et τ ((z⁻¹ : (Etau F τ)ˣ) : Etau F τ)] with v h1 h2
  exact unit_int _ h1 h2
end Places
end UpperTheory.V.Z.Sym.Glob
end
end

set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Glob.IotaEx := by
  intro F _ _ Δ
  exact ⟨⟨toRP (fun v => mapU (cv v) Δ) (ae_U Δ), fun _ _ => rfl⟩, ⟨toRP (fun v => mapD (cv v) Δ) (ae_D Δ), fun _ _ => rfl⟩,
    fun τ => ⟨toRP (fun v => Units.map (emap (cv v) τ : Etau F τ →* Etau (Kv v) (cv v τ))) (ae_E τ), fun _ _ => rfl⟩⟩
end UpperTheory.V.Z.Sym.Glob
