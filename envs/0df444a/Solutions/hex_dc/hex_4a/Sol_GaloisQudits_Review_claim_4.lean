-- Prove2me | solution 1 for GaloisQudits.Review.claim_4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T08:55:43.108786+00:00
-- url     : https://prove2.me/submissions/30c9c3e9-dc95-4c9a-af4d-2e09179f4855

import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace

set_option autoImplicit false

open GaloisQudits.Review

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n s : ℕ}

private theorem dual_coord (B : Module.Basis (Fin s) (ZMod 2) F) (x : F) (i : Fin s) :
    DB (dualBasis B) x i = tr F (B i * x) := by
  change B.traceDual.repr x i = _
  rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm]
  rfl

private theorem dual_entry (B : Module.Basis (Fin s) (ZMod 2) F) (i j : Fin s) :
    tr F (B i * dualBasis B j) = if i = j then 1 else 0 :=
  B.trace_mul_traceDual i j

private theorem trace_coords (B : Module.Basis (Fin s) (ZMod 2) F) (x y : F) :
    tr F (x * y) = DB B x ⬝ᵥ DB (dualBasis B) y := by
  let form := Algebra.traceForm (ZMod 2) F
  calc
    tr F (x * y) = form.flip y (∑ i, B.repr x i • B i) := by rw [B.sum_repr]; rfl
    _ = DB B x ⬝ᵥ DB (dualBasis B) y := by
      rw [map_sum, dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      change B.repr x i * tr F (B i * y) = DB B x i * DB (dualBasis B) y i
      rw [← dual_coord]
      rfl

private theorem trace_vec_coords (B : Fin n → Module.Basis (Fin s) (ZMod 2) F)
    (v w : Fin n → F) :
    tr F (v ⬝ᵥ w) = DBvec B v ⬝ᵥ DBvec (dualColl B) w := by
  simp only [dotProduct, map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => trace_coords (B i) (v i) (w i)

private noncomputable def coordsEquiv (B : Fin n → Module.Basis (Fin s) (ZMod 2) F) :
    (Fin n → F) ≃ₗ[ZMod 2] (Fin n × Fin s → ZMod 2) :=
  { DBvec B with
    invFun := fun y i => (B i).equivFun.symm (fun j => y (i, j))
    left_inv := fun x => funext fun i => by
      change (B i).equivFun.symm ((B i).equivFun (x i)) = x i
      exact (B i).equivFun.symm_apply_apply _
    right_inv := fun y => funext fun ⟨i, j⟩ => by
      change (B i).equivFun ((B i).equivFun.symm (fun k => y (i, k))) j = y (i, j)
      rw [(B i).equivFun.apply_symm_apply] }

private theorem coordsEquiv_apply (B : Fin n → Module.Basis (Fin s) (ZMod 2) F) (x : Fin n → F) :
    coordsEquiv B x = DBvec B x := rfl

end

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {s : ℕ} (b : Module.Basis (Fin s) (ZMod 2) F) :
    Function.Injective (fun ρ : F => fun α : F => tr F (α * ρ)) ∧
    Function.Bijective (fun ρ : F => fun i : Fin s => tr F (b i * ρ)) ∧
    (∀ (ρ : F) (i : Fin s), tr F (b i * ρ) = DB (dualBasis b) ρ i) := by
  have hcoord : (fun ρ : F => fun i : Fin s => tr F (b i * ρ)) = (dualBasis b).equivFun := by
    funext ρ i
    exact (dual_coord b ρ i).symm
  refine ⟨?_, ?_, fun ρ i => (dual_coord b ρ i).symm⟩
  swap
  · rw [hcoord]
    exact (dualBasis b).equivFun.bijective
  intro x y h
  apply (dualBasis b).ext_elem_iff.mpr
  intro i
  change DB (dualBasis b) x i = DB (dualBasis b) y i
  rw [dual_coord, dual_coord]
  exact congrFun h (b i)
