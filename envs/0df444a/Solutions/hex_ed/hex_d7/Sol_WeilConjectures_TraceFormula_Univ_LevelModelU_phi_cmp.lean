-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Univ.LevelModelU.phi_cmp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T15:43:16.260197+00:00
-- url     : https://prove2.me/submissions/c257047e-7da1-4e66-9c6c-6be29df9b8ba

import Mathlib
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_1c.hex_1d.Def_WeilConjectures_TraceFormula_CorollaryUnivMain
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Theorems.hex_98.hex_38.Thm_WeilConjectures_TraceFormula_Model_Cx_htp_of_htp_comp
import Theorems.hex_8a.hex_57.Thm_WeilConjectures_TraceFormula_Model_htpic_of_htp
import Theorems.hex_75.hex_d3.Thm_WeilConjectures_TraceFormula_Univ_htp_tildeU

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Univ.LevelModelU.phi_cmp`

SGA 4½, Rapport sur la formule des traces, 4.11 (bounded complexes of finite free ℤ/ℓ^{ν+1}-modules). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal

namespace Cx

universe u v v'

variable {R : Type u} [CommRing R] {C : Cx.{u, v} R} {D : Cx.{u, v'} R}

end Cx

section Tilde

variable {R A : Type} [CommRing R] [CommRing A] (σ : R →+* A)

variable {σ}

variable (hσ : Function.Surjective σ)
include hσ

lemma exists_comp_eq {n : ℕ} (v : Fin n → A) : ∃ w : Fin n → R, σ ∘ w = v :=
  ⟨fun b ↦ (hσ (v b)).choose, funext fun b ↦ (hσ (v b)).choose_spec⟩

variable {r r' : ℕ → ℕ} {C : MatCx R r} {D : MatCx R r'}

omit hσ in
lemma map_mulVec_comp {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) (w : Fin n → R) :
    M.map σ *ᵥ (σ ∘ w) = σ ∘ (M *ᵥ w) :=
  funext fun j ↦ (RingHom.map_mulVec σ M w j).symm

end Tilde

end WeilConjectures.TraceFormula.Model

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal

universe u

variable (ℓ : ℕ) [Fact ℓ.Prime]


variable {ℓ}

omit [Fact ℓ.Prime] in
lemma redZ_surjective (ν : ℕ) : Function.Surjective (redZ (ℓ := ℓ) ν) :=
  ZMod.ringHom_surjective _

variable {ν : ℕ} {L : Cx.{0, 0} (ZMod (ℓ ^ (ν + 1)))} {N : ℕ}

variable {L₁ : Cx.{0, 0} (ZMod (ℓ ^ (ν + 1 + 1)))} [∀ i, Module.Flat (ZMod (ℓ ^ (ν + 1 + 1))) (L₁.X i)]

end WeilConjectures.TraceFormula.Model

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal

universe u

section Mat

variable {R : Type u} [CommRing R] {r r' r'' : ℕ → ℕ}

variable {C : MatCx R r} {D : MatCx R r'} {E : MatCx R r''}

lemma isChain_lin {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R} (hf : IsHom C D f) :
    Cx.IsChain C.toCx D.toCx (lin f) := fun i (x : Fin (r i) → R) ↦ by
  show f (i + 1) *ᵥ (C.d i *ᵥ x) = D.d i *ᵥ (f i *ᵥ x)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hf i]

lemma lin_mul_apply {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R}
    {g : ∀ i, Matrix (Fin (r'' i)) (Fin (r' i)) R} (i : ℕ) (x : C.toCx.X i) :
    lin (C := C) (D := E) (fun i ↦ g i * f i) i x = lin (C := D) (D := E) g i
      (lin (C := C) (D := D) f i x) :=
  (Matrix.mulVec_mulVec (x : Fin (r i) → R) (g i) (f i)).symm

lemma toCx_bound {N : ℕ} (hr : ∀ i, N < i → r i = 0) :
    ∀ i, N < i → Subsingleton (C.toCx.X i) := fun i hi ↦ by
  change Subsingleton (Fin (r i) → R)
  rw [hr i hi]
  infer_instance

instance instProjectiveXToCx (i : ℕ) : Module.Projective R (C.toCx.X i) :=
  inferInstanceAs (Module.Projective R (Fin (r i) → R))

end Mat

end WeilConjectures.TraceFormula.Model

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model

universe u u' v v' w w'

section Tilde

variable {R A : Type} [CommRing R] [CommRing A] (σ : R →+* A)

variable {σ}

lemma tildeU_comp {n : ℕ} {M : Type w} [AddCommGroup M] [Module A M] (g : (Fin n → R) →ₛₗ[σ] M)
    (w : Fin n → R) : tildeU σ g (σ ∘ w) = g w := by
  have hw : w = ∑ b, w b • (Pi.single b 1 : Fin n → R) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hw]
  rw [map_sum, tildeU, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smulₛₗ]
  rfl

variable (hσ : Function.Surjective σ)
include hσ

variable {r r' : ℕ → ℕ} {C : MatCx R r} {D : MatCx R r'}

lemma tildeU_comp_lin {L : Cx.{0, w} A} (g : ∀ i, (Fin (r' i) → R) →ₛₗ[σ] L.X i)
    (M : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R) (i : ℕ) (v : Fin (r i) → A) :
    tildeU σ (n := r i) ((g i).comp (M i).mulVecLin) v =
      tildeU σ (n := r' i) (g i) ((M i).map σ *ᵥ v) := by
  obtain ⟨w, rfl⟩ := exists_comp_eq hσ v
  rw [map_mulVec_comp, tildeU_comp, tildeU_comp]
  rfl

lemma tildeU_lin_comp {L L' : Cx.{0, w} A} (g : ∀ i, (Fin (r i) → R) →ₛₗ[σ] L.X i)
    (k : ∀ i, L.X i →ₗ[A] L'.X i) (i : ℕ) (v : Fin (r i) → A) :
    tildeU σ (n := r i) ((k i).comp (g i)) v = k i (tildeU σ (n := r i) (g i) v) := by
  obtain ⟨w, rfl⟩ := exists_comp_eq hσ v
  rw [tildeU_comp, tildeU_comp]
  rfl

end Tilde

end WeilConjectures.TraceFormula.Univ

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Minimal

universe u w

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {ν : ℕ} {L : Cx.{0, w} (ZMod (ℓ ^ (ν + 1)))} {N : ℕ}

variable {L₁ : Cx.{0, w} (ZMod (ℓ ^ (ν + 1 + 1)))}

omit [Fact ℓ.Prime] in
/-- **Frobenius and comparison of levels** (SGA 4½, Rapport 4.11): under the comparison `K`, the reduction of
`φ₁` and `φ` agree up to homotopy. -/
theorem _root_.solution (P : LevelModelU L N) (P₁ : LevelModelU L₁ N)
    {ρ : ∀ i, L₁.X i →ₛₗ[redZ (ℓ := ℓ) ν] L.X i} (hρ : Cx.IsChain L₁ L ρ)
    {F : ∀ i, L.X i →ₗ[ZMod (ℓ ^ (ν + 1))] L.X i} (hF : Cx.IsChain L L F)
    {F₁ : ∀ i, L₁.X i →ₗ[ZMod (ℓ ^ (ν + 1 + 1))] L₁.X i}
    (hρF : Cx.Htp L₁ L (fun i ↦ (ρ i).comp (F₁ i)) fun i ↦ (F i).comp (ρ i))
    {φ : ∀ i, Matrix (Fin (P.r i)) (Fin (P.r i)) (ZMod (ℓ ^ (ν + 1)))} (hφ : P.C.IsEndo φ)
    (hφu : Cx.Htp P.C.toCx L (fun i ↦ (P.u i).comp (lin (C := P.C) (D := P.C) φ i))
      fun i ↦ (F i).comp (P.u i))
    {φ₁ : ∀ i, Matrix (Fin (P₁.r i)) (Fin (P₁.r i)) (ZMod (ℓ ^ (ν + 1 + 1)))}
    (hφ₁ : P₁.C.IsEndo φ₁)
    (hφu₁ : Cx.Htp P₁.C.toCx L₁ (fun i ↦ (P₁.u i).comp (lin (C := P₁.C) (D := P₁.C) φ₁ i))
      fun i ↦ (F₁ i).comp (P₁.u i))
    (K : HEquiv (P₁.C.map (redZ (ℓ := ℓ) ν)) P.C)
    (hK : Cx.Htp (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx L
      (fun i ↦ (P.u i).comp (lin (C := P₁.C.map (redZ (ℓ := ℓ) ν)) (D := P.C) K.f i))
      (P₁.ut ρ)) :
    Htpic (P₁.C.map (redZ (ℓ := ℓ) ν)) P.C
      (fun i ↦ K.f i * (φ₁ i).map (redZ (ℓ := ℓ) ν)) fun i ↦ φ i * K.f i := by
  have hσ := redZ_surjective (ℓ := ℓ) ν
  have hE : Cx.IsChain (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx
      (lin (C := P₁.C.map (redZ (ℓ := ℓ) ν)) (D := P₁.C.map (redZ (ℓ := ℓ) ν))
        fun i ↦ (φ₁ i).map (redZ (ℓ := ℓ) ν)) :=
    isChain_lin (C := P₁.C.map (redZ (ℓ := ℓ) ν)) (D := P₁.C.map (redZ (ℓ := ℓ) ν))
      ((IsHom.endo_iff.mpr hφ₁).map (redZ (ℓ := ℓ) ν))
  have ha : IsHom (P₁.C.map (redZ (ℓ := ℓ) ν)) P.C
      fun i ↦ K.f i * (φ₁ i).map (redZ (ℓ := ℓ) ν) :=
    ((IsHom.endo_iff.mpr hφ₁).map (redZ (ℓ := ℓ) ν)).comp K.hf
  have hb : IsHom (P₁.C.map (redZ (ℓ := ℓ) ν)) P.C fun i ↦ φ i * K.f i := K.hf.comp hφ
  refine htpic_of_htp (Cx.htp_of_htp_comp (toCx_bound (C := P₁.C.map (redZ (ℓ := ℓ) ν))
    P₁.r_eq_zero) P.hu P.hq (isChain_lin ha) (isChain_lin hb) ?_)
  have h1 := hK.comp_right hE
  have h2 : Cx.Htp (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx L
      (fun i ↦ tildeU (redZ (ℓ := ℓ) ν) (n := P₁.r i) ((ρ i).comp ((P₁.u i).comp
        (lin (C := P₁.C) (D := P₁.C) φ₁ i))))
      fun i ↦ tildeU (redZ (ℓ := ℓ) ν) (n := P₁.r i) ((ρ i).comp ((F₁ i).comp (P₁.u i))) :=
    htp_tildeU hσ (hφu₁.comp_left hρ)
  have h3 : Cx.Htp (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx L
      (fun i ↦ tildeU (redZ (ℓ := ℓ) ν) (n := P₁.r i) (((ρ i).comp (F₁ i)).comp (P₁.u i)))
      fun i ↦ tildeU (redZ (ℓ := ℓ) ν) (n := P₁.r i) (((F i).comp (ρ i)).comp (P₁.u i)) :=
    htp_tildeU hσ (hρF.comp_right P₁.hu)
  have h4 := hK.symm.comp_left hF
  have h5 := hφu.symm.comp_right
    (isChain_lin (C := P₁.C.map (redZ (ℓ := ℓ) ν)) (D := P.C) K.hf)
  have h2' : Cx.Htp (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx L
      (fun i ↦ (P₁.ut ρ i).comp (lin (C := P₁.C.map (redZ (ℓ := ℓ) ν))
        (D := P₁.C.map (redZ (ℓ := ℓ) ν)) (fun i ↦ (φ₁ i).map (redZ (ℓ := ℓ) ν)) i))
      fun i ↦ tildeU (redZ (ℓ := ℓ) ν) (n := P₁.r i) ((ρ i).comp ((F₁ i).comp (P₁.u i))) :=
    h2.congr (fun i x ↦ tildeU_comp_lin hσ (fun i ↦ (ρ i).comp (P₁.u i)) φ₁ i x)
      fun _ _ ↦ rfl
  have h3' : Cx.Htp (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx L
      (fun i ↦ tildeU (redZ (ℓ := ℓ) ν) (n := P₁.r i) ((ρ i).comp ((F₁ i).comp (P₁.u i))))
      fun i ↦ (F i).comp (P₁.ut ρ i) :=
    h3.congr (fun _ _ ↦ rfl) fun i x ↦ tildeU_lin_comp hσ (fun i ↦ (ρ i).comp (P₁.u i)) F i x
  have H := (((h1.trans h2').trans h3').trans h4).trans h5
  exact H.congr
    (fun i x ↦ congrArg (P.u i) (lin_mul_apply (C := P₁.C.map (redZ (ℓ := ℓ) ν))
      (D := P₁.C.map (redZ (ℓ := ℓ) ν)) (E := P.C) i x).symm)
    fun i x ↦ congrArg (P.u i) (lin_mul_apply (C := P₁.C.map (redZ (ℓ := ℓ) ν)) (D := P.C)
      (E := P.C) i x).symm

end WeilConjectures.TraceFormula.Univ
