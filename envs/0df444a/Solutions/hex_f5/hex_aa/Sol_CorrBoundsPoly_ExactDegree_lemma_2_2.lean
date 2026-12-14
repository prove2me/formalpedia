-- Prove2me | solution 1 for CorrBoundsPoly.ExactDegree.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:33:34.134181+00:00
-- url     : https://prove2.me/submissions/55cef910-00f1-4427-ac96-d68b28a0f5ca

import Mathlib
import Definitions.hex_88.hex_cf.Def_CorrBoundsPoly_ExactDegree_Filtration

open CorrBoundsPoly.ExactDegree

namespace P2M_f5aad489

open TensorProduct

variable {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- the operator `N = T ⊗ 1 + 1 ⊗ S` -/
noncomputable abbrev Nop (T : V →ₗ[K] V) (S : W →ₗ[K] W) : V ⊗[K] W →ₗ[K] V ⊗[K] W :=
  TensorProduct.map T LinearMap.id + TensorProduct.map LinearMap.id S

lemma Nop_tmul (T : V →ₗ[K] V) (S : W →ₗ[K] W) (v : V) (w : W) :
    Nop T S (v ⊗ₜ w) = T v ⊗ₜ w + v ⊗ₜ S w := by
  simp [Nop]

lemma sq_zero [CharP K 2] (T : V →ₗ[K] V) (S : W →ₗ[K] W) (hT : T ∘ₗ T = 0)
    (hS : S ∘ₗ S = 0) :
    (TensorProduct.map T LinearMap.id + TensorProduct.map LinearMap.id S) ∘ₗ
        (TensorProduct.map T LinearMap.id + TensorProduct.map LinearMap.id S) = 0 := by
  have h1 : TensorProduct.map T (LinearMap.id : W →ₗ[K] W) ∘ₗ
      TensorProduct.map T LinearMap.id = 0 := by
    rw [← TensorProduct.map_comp, hT, TensorProduct.map_zero_left]
  have h2 : TensorProduct.map (LinearMap.id : V →ₗ[K] V) S ∘ₗ
      TensorProduct.map LinearMap.id S = 0 := by
    rw [← TensorProduct.map_comp, hS, TensorProduct.map_zero_right]
  have h3 : TensorProduct.map T (LinearMap.id : W →ₗ[K] W) ∘ₗ
      TensorProduct.map LinearMap.id S = TensorProduct.map T S := by
    rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  have h4 : TensorProduct.map (LinearMap.id : V →ₗ[K] V) S ∘ₗ
      TensorProduct.map T LinearMap.id = TensorProduct.map T S := by
    rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, h1, h2, h3, h4, zero_add,
    add_zero, ← two_smul K (TensorProduct.map T S), CharTwo.two_eq_zero, zero_smul]

lemma inj_main (T : V →ₗ[K] V) (S : W →ₗ[K] W) (hT : T ∘ₗ T = 0)
    (C : Submodule K V) (hC : IsCompl (LinearMap.ker T) C)
    (H₀ : Submodule K (LinearMap.ker T))
    (hH : IsCompl ((LinearMap.range T).comap (LinearMap.ker T).subtype) H₀)
    (D : Submodule K W) (hD : IsCompl (LinearMap.ker S) D) :
    Function.Injective (Nop T S ∘ₗ
      ((TensorProduct.map C.subtype (LinearMap.id : W →ₗ[K] W)).coprod
        (TensorProduct.map ((LinearMap.ker T).subtype ∘ₗ H₀.subtype) D.subtype))) := by
  set ιC : C →ₗ[K] V := C.subtype with hιC
  set ιH : H₀ →ₗ[K] V := (LinearMap.ker T).subtype ∘ₗ H₀.subtype with hιH
  set ιD : D →ₗ[K] W := D.subtype with hιD
  have hTT : ∀ v, T (T v) = 0 := fun v => by
    have := LinearMap.congr_fun hT v
    simpa using this
  have hTιH : ∀ h, T (ιH h) = 0 := fun h => LinearMap.mem_ker.mp (h : LinearMap.ker T).2
  -- injectivity facts
  have i1 : Function.Injective (T ∘ₗ ιC) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h1 : (c : V) ∈ LinearMap.ker T := hc
    exact Subtype.ext ((Submodule.disjoint_def.mp hC.disjoint) (c : V) h1 c.2)
  have i2 : Function.Injective ((LinearMap.ker T).mkQ ∘ₗ ιC) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h1 : (c : V) ∈ LinearMap.ker T := by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
      exact hc
    exact Subtype.ext ((Submodule.disjoint_def.mp hC.disjoint) (c : V) h1 c.2)
  have i3 : Function.Injective ((LinearMap.range T).mkQ ∘ₗ ιH) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    have h1 : (h : LinearMap.ker T) ∈ (LinearMap.range T).comap (LinearMap.ker T).subtype := by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hh
      exact hh
    exact Subtype.ext ((Submodule.disjoint_def.mp hH.disjoint) (h : LinearMap.ker T) h1 h.2)
  have i4 : Function.Injective (S ∘ₗ ιD) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    have h1 : (d : W) ∈ LinearMap.ker S := hd
    exact Subtype.ext ((Submodule.disjoint_def.mp hD.disjoint) (d : W) h1 d.2)
  have iid : Function.Injective (LinearMap.id : W →ₗ[K] W) := fun a b h => h
  -- linear map identities
  have F1 : Nop T S ∘ₗ TensorProduct.map ιC LinearMap.id =
      TensorProduct.map (T ∘ₗ ιC) LinearMap.id + TensorProduct.map ιC S := by
    apply TensorProduct.ext'
    intro c w
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, Nop_tmul]
  have F2 : Nop T S ∘ₗ TensorProduct.map ιH ιD = TensorProduct.map ιH (S ∘ₗ ιD) := by
    apply TensorProduct.ext'
    intro h d
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, Nop_tmul, hTιH,
      TensorProduct.zero_tmul, zero_add]
  have G1 : TensorProduct.map (LinearMap.ker T).mkQ (LinearMap.id : W →ₗ[K] W) ∘ₗ
      TensorProduct.map (T ∘ₗ ιC) LinearMap.id = 0 := by
    apply TensorProduct.ext'
    intro c w
    have : (LinearMap.ker T).mkQ (T (ιC c)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker, hTT]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, this, TensorProduct.zero_tmul,
      LinearMap.zero_apply]
  have G2 : TensorProduct.map (LinearMap.ker T).mkQ (LinearMap.id : W →ₗ[K] W) ∘ₗ
      TensorProduct.map ιC S =
        TensorProduct.map ((LinearMap.ker T).mkQ ∘ₗ ιC) LinearMap.id ∘ₗ
          TensorProduct.map LinearMap.id S := by
    apply TensorProduct.ext'
    intro c w
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  have G3 : TensorProduct.map (LinearMap.ker T).mkQ (LinearMap.id : W →ₗ[K] W) ∘ₗ
      TensorProduct.map ιH (S ∘ₗ ιD) = 0 := by
    apply TensorProduct.ext'
    intro h d
    have : (LinearMap.ker T).mkQ (ιH h) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker, hTιH]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, this, TensorProduct.zero_tmul,
      LinearMap.zero_apply]
  have G4 : TensorProduct.map ιC S = TensorProduct.map ιC (LinearMap.id : W →ₗ[K] W) ∘ₗ
      TensorProduct.map LinearMap.id S := by
    apply TensorProduct.ext'
    intro c w
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  have G5 : TensorProduct.map (LinearMap.range T).mkQ (LinearMap.id : W →ₗ[K] W) ∘ₗ
      TensorProduct.map (T ∘ₗ ιC) LinearMap.id = 0 := by
    apply TensorProduct.ext'
    intro c w
    have : (LinearMap.range T).mkQ (T (ιC c)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self T _
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, this, TensorProduct.zero_tmul,
      LinearMap.zero_apply]
  have G6 : TensorProduct.map (LinearMap.range T).mkQ (LinearMap.id : W →ₗ[K] W) ∘ₗ
      TensorProduct.map ιH (S ∘ₗ ιD) =
        TensorProduct.map ((LinearMap.range T).mkQ ∘ₗ ιH) (S ∘ₗ ιD) := by
    apply TensorProduct.ext'
    intro h d
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  -- main argument
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨x, y⟩ hxy
  have e0 : TensorProduct.map (T ∘ₗ ιC) LinearMap.id x + TensorProduct.map ιC S x +
      TensorProduct.map ιH (S ∘ₗ ιD) y = 0 := by
    have h1 : (Nop T S ∘ₗ ((TensorProduct.map ιC LinearMap.id).coprod
        (TensorProduct.map ιH ιD))) (x, y) =
        (Nop T S ∘ₗ TensorProduct.map ιC LinearMap.id) x +
          (Nop T S ∘ₗ TensorProduct.map ιH ιD) y := by
      simp only [LinearMap.comp_apply, LinearMap.coprod_apply, map_add]
    rw [h1, F1, F2] at hxy
    simpa only [LinearMap.add_apply] using hxy
  have e1 : TensorProduct.map (LinearMap.id : C →ₗ[K] C) S x = 0 := by
    have g1 := LinearMap.congr_fun G1 x
    have g2 := LinearMap.congr_fun G2 x
    have g3 := LinearMap.congr_fun G3 y
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at g1 g3
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at g2
    have h2 := congrArg (TensorProduct.map (LinearMap.ker T).mkQ (LinearMap.id : W →ₗ[K] W)) e0
    rw [map_add, map_add, map_zero, g1, g2, g3, zero_add, add_zero] at h2
    exact TensorProduct.map_injective_of_flat_flat _ _ i2 iid (h2.trans (map_zero _).symm)
  have e2 : TensorProduct.map ιC S x = 0 := by
    rw [G4, LinearMap.comp_apply, e1, map_zero]
  rw [e2, add_zero] at e0
  have hy : y = 0 := by
    have g5 := LinearMap.congr_fun G5 x
    have g6 := LinearMap.congr_fun G6 y
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at g5
    rw [LinearMap.comp_apply] at g6
    have h3 := congrArg (TensorProduct.map (LinearMap.range T).mkQ (LinearMap.id : W →ₗ[K] W)) e0
    rw [map_add, map_zero, g5, g6, zero_add] at h3
    exact TensorProduct.map_injective_of_flat_flat _ _ i3 i4 (h3.trans (map_zero _).symm)
  rw [hy, map_zero, add_zero] at e0
  have hx : x = 0 :=
    TensorProduct.map_injective_of_flat_flat _ _ i1 iid (e0.trans (map_zero _).symm)
  exact Prod.ext hx hy

lemma range_le (T : V →ₗ[K] V) (S : W →ₗ[K] W) (hT : T ∘ₗ T = 0) (hS : S ∘ₗ S = 0)
    (C : Submodule K V) (hC : IsCompl (LinearMap.ker T) C)
    (H₀ : Submodule K (LinearMap.ker T))
    (hH : IsCompl ((LinearMap.range T).comap (LinearMap.ker T).subtype) H₀)
    (D : Submodule K W) (hD : IsCompl (LinearMap.ker S) D) :
    LinearMap.range (Nop T S) ≤ LinearMap.range (Nop T S ∘ₗ
      ((TensorProduct.map C.subtype (LinearMap.id : W →ₗ[K] W)).coprod
        (TensorProduct.map ((LinearMap.ker T).subtype ∘ₗ H₀.subtype) D.subtype))) := by
  set ι := ((TensorProduct.map C.subtype (LinearMap.id : W →ₗ[K] W)).coprod
      (TensorProduct.map ((LinearMap.ker T).subtype ∘ₗ H₀.subtype) D.subtype)) with hι
  have hTT : ∀ v, T (T v) = 0 := fun v => by
    have := LinearMap.congr_fun hT v
    simpa using this
  have hSS : ∀ w, S (S w) = 0 := fun w => by
    have := LinearMap.congr_fun hS w
    simpa using this
  have memC : ∀ (c : C) (w : W), Nop T S ((c : V) ⊗ₜ w) ∈ LinearMap.range (Nop T S ∘ₗ ι) := by
    intro c w
    refine ⟨(c ⊗ₜ w, 0), ?_⟩
    rw [LinearMap.comp_apply, hι, LinearMap.coprod_apply, map_zero, add_zero,
      TensorProduct.map_tmul, LinearMap.id_apply, Submodule.coe_subtype]
  have memTC : ∀ (c : C) (w : W), Nop T S (T c ⊗ₜ w) ∈ LinearMap.range (Nop T S ∘ₗ ι) := by
    intro c w
    have : Nop T S (T c ⊗ₜ w) = Nop T S ((c : V) ⊗ₜ S w) := by
      rw [Nop_tmul, Nop_tmul, hTT, hSS, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        zero_add, add_zero]
    rw [this]
    exact memC c (S w)
  have memH : ∀ (h : H₀) (w : W),
      Nop T S (((h : LinearMap.ker T) : V) ⊗ₜ w) ∈ LinearMap.range (Nop T S ∘ₗ ι) := by
    intro h w
    have hw : w ∈ LinearMap.ker S ⊔ D := by rw [hD.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨k, hk, d, hd, rfl⟩ := Submodule.mem_sup.mp hw
    refine ⟨(0, h ⊗ₜ ⟨d, hd⟩), ?_⟩
    have hTh : T ((h : LinearMap.ker T) : V) = 0 := LinearMap.mem_ker.mp (h : LinearMap.ker T).2
    have hSk : S k = 0 := LinearMap.mem_ker.mp hk
    rw [LinearMap.comp_apply, hι, LinearMap.coprod_apply, map_zero, zero_add,
      TensorProduct.map_tmul, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.coe_subtype,
      Submodule.coe_subtype, Nop_tmul, Nop_tmul, hTh, TensorProduct.zero_tmul,
      TensorProduct.zero_tmul, zero_add, zero_add, map_add, hSk, zero_add]
  have key : ∀ v w, Nop T S (v ⊗ₜ w) ∈ LinearMap.range (Nop T S ∘ₗ ι) := by
    intro v w
    have hv : v ∈ LinearMap.ker T ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
    have hk' : (⟨k, hk⟩ : LinearMap.ker T) ∈
        (LinearMap.range T).comap (LinearMap.ker T).subtype ⊔ H₀ := by
      rw [hH.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, h, hh, hah⟩ := Submodule.mem_sup.mp hk'
    have hkah : k = (a : V) + (h : V) := by
      have := congrArg Subtype.val hah
      rw [Submodule.coe_add] at this
      exact this.symm
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at ha
    obtain ⟨v', hv'⟩ := ha
    have hv'' : v' ∈ LinearMap.ker T ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨k', hk'', c', hc', rfl⟩ := Submodule.mem_sup.mp hv''
    have hTa : (a : V) = T c' := by
      rw [← hv', map_add, LinearMap.mem_ker.mp hk'', zero_add]
    rw [TensorProduct.add_tmul, map_add, hkah, TensorProduct.add_tmul, map_add, hTa]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact memTC ⟨c', hc'⟩ w
    · exact memH ⟨h, hh⟩ w
    · exact memC ⟨c, hc⟩ w
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul v w => exact key v w
  | add z₁ z₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂

lemma hOp_main [FiniteDimensional K V] [FiniteDimensional K W]
    (T : V →ₗ[K] V) (S : W →ₗ[K] W) (hT : T ∘ₗ T = 0) (hS : S ∘ₗ S = 0) :
    hOp (Nop T S) = hOp T * hOp S := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker T)
  obtain ⟨H₀, hH⟩ := Submodule.exists_isCompl
    ((LinearMap.range T).comap (LinearMap.ker T).subtype)
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (LinearMap.ker S)
  have hinj := inj_main T S hT C hC H₀ hH D hD
  have hrange := range_le T S hT hS C hC H₀ hH D hD
  have hRK : LinearMap.range T ≤ LinearMap.ker T := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    have := LinearMap.congr_fun hT v
    simpa using this
  have dC : Module.finrank K C = Module.finrank K (LinearMap.range T) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 := LinearMap.finrank_range_add_finrank_ker T
    omega
  have dH : Module.finrank K V =
      2 * Module.finrank K (LinearMap.range T) + Module.finrank K H₀ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hH
    have h2 : Module.finrank K ((LinearMap.range T).comap (LinearMap.ker T).subtype) =
        Module.finrank K (LinearMap.range T) :=
      (Submodule.comapSubtypeEquivOfLe hRK).finrank_eq
    have h3 := LinearMap.finrank_range_add_finrank_ker T
    omega
  have dD : Module.finrank K D = Module.finrank K (LinearMap.range S) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hD
    have h2 := LinearMap.finrank_range_add_finrank_ker S
    omega
  have drange : Module.finrank K (LinearMap.range (Nop T S)) =
      Module.finrank K C * Module.finrank K W + Module.finrank K H₀ * Module.finrank K D := by
    have h1 := le_antisymm hrange (LinearMap.range_comp_le_range _ _)
    rw [h1, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
      Module.finrank_tensorProduct, Module.finrank_tensorProduct]
  unfold hOp
  rw [Module.finrank_tensorProduct, drange, dC, dD, dH]
  push_cast
  ring

end P2M_f5aad489

open P2M_f5aad489 in
theorem solution {K V W : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (T : V →ₗ[K] V) (S : W →ₗ[K] W) (hT : T ∘ₗ T = 0) (hS : S ∘ₗ S = 0) :
    (TensorProduct.map T LinearMap.id + TensorProduct.map LinearMap.id S) ∘ₗ
        (TensorProduct.map T LinearMap.id + TensorProduct.map LinearMap.id S) = 0 ∧
      hOp (TensorProduct.map T LinearMap.id + TensorProduct.map LinearMap.id S) =
        hOp T * hOp S :=
  ⟨sq_zero T S hT hS, hOp_main T S hT hS⟩

#print axioms solution
