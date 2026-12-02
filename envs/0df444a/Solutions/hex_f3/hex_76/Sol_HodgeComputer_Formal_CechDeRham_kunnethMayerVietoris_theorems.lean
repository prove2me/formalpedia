-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.kunnethMayerVietoris_theorems
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:20:19.727657+00:00
-- url     : https://prove2.me/submissions/e61bf2ec-f2cb-40ef-94de-d74d13c7b7ed

import Definitions.hex_55.hex_94.Def_HodgeComputerFormal_CechDeRham_KunnethMayerVietoris

set_option autoImplicit false

noncomputable section

open TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

section TwoOfThree

variable {K : Type u} [CommRing K]

theorem KChainMap.isQuasiIso_of_comp_left {A B C : KComplex.{u, v} K} {g : KChainMap B C}
    {f : KChainMap A B} (hgf : (g.comp f).IsQuasiIso) (hg : g.IsQuasiIso) : f.IsQuasiIso := by
  intro n
  have h := hgf n
  rw [KChainMap.mapH_comp] at h
  refine ⟨fun x y hxy => h.1 ?_, fun y => ?_⟩
  · change g.mapH n (f.mapH n x) = g.mapH n (f.mapH n y)
    rw [hxy]
  · obtain ⟨x, hx⟩ := h.2 (g.mapH n y)
    exact ⟨x, (hg n).1 hx⟩

theorem KChainMap.isQuasiIso_of_comp_right {A B C : KComplex.{u, v} K} {g : KChainMap B C}
    {f : KChainMap A B} (hgf : (g.comp f).IsQuasiIso) (hf : f.IsQuasiIso) : g.IsQuasiIso := by
  intro n
  have h := hgf n
  rw [KChainMap.mapH_comp] at h
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨x', rfl⟩ := (hf n).2 x
    obtain ⟨y', rfl⟩ := (hf n).2 y
    have hxy' : x' = y' := h.1 hxy
    rw [hxy']
  · obtain ⟨x, hx⟩ := h.2 z
    exact ⟨f.mapH n x, hx⟩

/-- Two-out-of-three on a commuting square `b ∘ t = r ∘ a`: if `a`, `r`, `b` are quasi-isos, so is
`t`. -/
theorem KChainMap.isQuasiIso_of_square {A B C D : KComplex.{u, v} K}
    {t : KChainMap A B} {a : KChainMap A C} {b : KChainMap B D} {r : KChainMap C D}
    (hsq : b.comp t = r.comp a) (ha : a.IsQuasiIso) (hr : r.IsQuasiIso) (hb : b.IsQuasiIso) :
    t.IsQuasiIso := by
  have h : (b.comp t).IsQuasiIso := by rw [hsq]; exact hr.comp ha
  exact KChainMap.isQuasiIso_of_comp_left h hb

/-- **Abstract Mayer–Vietoris step.** Restrictions `rA : A → A₁`, `sA : A → A₂`, `rA' : A₂ → A₁₂`,
`sA₁ : A₁ → A₁₂` (similarly on the `B`-side) with strictly commuting comparison maps `κ•`. If both
excision maps `Fib(rA) → Fib(rA')` and `Fib(rB) → Fib(rB')` are quasi-isomorphisms and
`κ₁, κ₂, κ₁₂` are quasi-isomorphisms, then so is `κ`. -/
theorem KChainMap.isQuasiIso_of_mv
    {A A₁ A₂ A₁₂ B B₁ B₂ B₁₂ : KComplex.{u, v} K}
    {rA : KChainMap A A₁} {rA' : KChainMap A₂ A₁₂} {sA : KChainMap A A₂}
    {sA₁ : KChainMap A₁ A₁₂} (hA : rA'.comp sA = sA₁.comp rA)
    {rB : KChainMap B B₁} {rB' : KChainMap B₂ B₁₂} {sB : KChainMap B B₂}
    {sB₁ : KChainMap B₁ B₁₂} (hB : rB'.comp sB = sB₁.comp rB)
    (κ : KChainMap A B) (κ₁ : KChainMap A₁ B₁) (κ₂ : KChainMap A₂ B₂) (κ₁₂ : KChainMap A₁₂ B₁₂)
    (h₁ : rB.comp κ = κ₁.comp rA) (h₂ : sB.comp κ = κ₂.comp sA)
    (h₁₂ : rB'.comp κ₂ = κ₁₂.comp rA') (h₁₂' : sB₁.comp κ₁ = κ₁₂.comp sA₁)
    (hexA : (KComplex.fibMap sA sA₁ hA).IsQuasiIso)
    (hexB : (KComplex.fibMap sB sB₁ hB).IsQuasiIso)
    (hκ₁ : κ₁.IsQuasiIso) (hκ₂ : κ₂.IsQuasiIso) (hκ₁₂ : κ₁₂.IsQuasiIso) : κ.IsQuasiIso := by
  have hsq : (KComplex.fibMap sB sB₁ hB).comp (KComplex.fibMap κ κ₁ h₁) =
      (KComplex.fibMap κ₂ κ₁₂ h₁₂).comp (KComplex.fibMap sA sA₁ hA) := by
    apply KChainMap.ext; intro n
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · exact LinearMap.congr_fun (congrArg (fun φ => KChainMap.f φ n) h₂) p.1
    · exact LinearMap.congr_fun (congrArg (fun φ => KChainMap.f φ (n - 1)) h₁₂') p.2
  have hbot : ((KComplex.fibMap κ₂ κ₁₂ h₁₂).comp (KComplex.fibMap sA sA₁ hA)).IsQuasiIso :=
    (KComplex.fibMap_isQuasiIso κ₂ κ₁₂ h₁₂ hκ₂ hκ₁₂).comp hexA
  rw [← hsq] at hbot
  have htop := KChainMap.isQuasiIso_of_comp_left hbot hexB
  exact fibMap_isQuasiIso_left κ κ₁ h₁ htop hκ₁

lemma tensorSwap_isQuasiIso (A B : KComplex.{u, v} K) : (tensorSwap A B).IsQuasiIso := by
  intro n
  refine ⟨Function.LeftInverse.injective (g := (tensorSwap B A).mapH n) fun x => ?_,
    Function.RightInverse.surjective (g := (tensorSwap B A).mapH n) fun y => ?_⟩
  · have := LinearMap.congr_fun (KChainMap.mapH_comp (tensorSwap B A) (tensorSwap A B) n).symm x
    rw [tensorSwap_comp_self, KChainMap.mapH_id] at this
    exact this
  · have := LinearMap.congr_fun (KChainMap.mapH_comp (tensorSwap A B) (tensorSwap B A) n).symm y
    rw [tensorSwap_comp_self, KChainMap.mapH_id] at this
    exact this

/-- Transport of a chain map along a degree equality commutes with `objEq`. -/
lemma KChainMap.f_objEq {A B : KComplex.{u, v} K} (φ : KChainMap A B) {i j : ℤ} (hij : i = j)
    (x : A.obj i) : φ.f j (A.objEq hij x) = B.objEq hij (φ.f i x) := by
  subst hij; rfl

/-- Naturality of `tensorFibMap` with respect to morphisms of arrows. -/
lemma tensorFibMap_natural {A₁ B₁ A₂ B₂ C : KComplex.{u, v} K}
    {f₁ : KChainMap A₁ B₁} {f₂ : KChainMap A₂ B₂}
    (gA : KChainMap A₁ A₂) (gB : KChainMap B₁ B₂) (hsq : f₂.comp gA = gB.comp f₁)
    (hB₁ : B₁.IsNatSupported) (hB₂ : B₂.IsNatSupported)
    (hsq' : (tensorChainMap f₂ (KChainMap.id C)).comp (tensorChainMap gA (KChainMap.id C)) =
      (tensorChainMap gB (KChainMap.id C)).comp (tensorChainMap f₁ (KChainMap.id C))) :
    (KComplex.fibMap (tensorChainMap gA (KChainMap.id C)) (tensorChainMap gB (KChainMap.id C))
        hsq').comp (tensorFibMap (C := C) f₁ hB₁) =
      (tensorFibMap (C := C) f₂ hB₂).comp
        (tensorChainMap (KComplex.fibMap gA gB hsq) (KChainMap.id C)) := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc k =>
    have hsub : Subsingleton
        ((KComplex.fib (tensorChainMap f₂ (KChainMap.id C))).obj (Int.negSucc k)) :=
      KComplex.fib_isNatSupported _ (tensorComplex_isNatSupported A₂ C)
        (tensorComplex_isNatSupported B₂ C) k
    exact LinearMap.ext fun _ => @Subsingleton.elim _ hsub _ _
  | ofNat m =>
    refine LinearMap.ext fun (x : (tensorBicomplex (KComplex.fib f₁) C).totObj m) =>
      Prod.ext ?_ ?_
    · funext p q h
      have hmap : TensorProduct.map (gA.f (Int.ofNat p))
            (LinearMap.id : C.obj (Int.ofNat q) →ₗ[K] C.obj (Int.ofNat q)) ∘ₗ
          TensorProduct.map (LinearMap.fst K (A₁.obj (Int.ofNat p)) (B₁.obj (Int.ofNat p - 1)))
            LinearMap.id =
        TensorProduct.map (LinearMap.fst K (A₂.obj (Int.ofNat p)) (B₂.obj (Int.ofNat p - 1)))
            LinearMap.id ∘ₗ
          TensorProduct.map ((KComplex.fibMap gA gB hsq).f (Int.ofNat p)) LinearMap.id :=
        TensorProduct.ext' fun _ _ => rfl
      exact LinearMap.congr_fun hmap (x p q h)
    · cases m with
      | zero =>
        have hsub : Subsingleton ((tensorComplex B₂ C).obj (Int.ofNat 0 - 1)) := by
          have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
          rw [this]; exact inferInstanceAs (Subsingleton PUnit)
        exact @Subsingleton.elim _ hsub _ _
      | succ m' =>
        have e : Int.ofNat m' = Int.ofNat (m' + 1) - 1 := by
          change (m' : ℤ) = (m' + 1 : ℤ) - 1; omega
        let projB₁ : ∀ p' : ℕ, (KComplex.fib f₁).obj (Int.ofNat (p' + 1)) →ₗ[K]
            B₁.obj (Int.ofNat p') :=
          fun p' => (B₁.objEq (show Int.ofNat (p' + 1) - 1 = Int.ofNat p' by
            change (p' + 1 : ℤ) - 1 = p'; omega)).toLinearMap.comp (LinearMap.snd K _ _)
        let projB₂ : ∀ p' : ℕ, (KComplex.fib f₂).obj (Int.ofNat (p' + 1)) →ₗ[K]
            B₂.obj (Int.ofNat p') :=
          fun p' => (B₂.objEq (show Int.ofNat (p' + 1) - 1 = Int.ofNat p' by
            change (p' + 1 : ℤ) - 1 = p'; omega)).toLinearMap.comp (LinearMap.snd K _ _)
        let gx₁ : (tensorBicomplex B₁ C).totObj m' := fun p' q h =>
          TensorProduct.map (projB₁ p') LinearMap.id (x (p' + 1) q ⟨by have := h.down; omega⟩)
        let y : (tensorBicomplex (KComplex.fib f₂) C).totObj (m' + 1) := fun p q h =>
          TensorProduct.map ((KComplex.fibMap gA gB hsq).f (Int.ofNat p)) LinearMap.id (x p q h)
        let gx₂ : (tensorBicomplex B₂ C).totObj m' := fun p' q h =>
          TensorProduct.map (projB₂ p') LinearMap.id (y (p' + 1) q ⟨by have := h.down; omega⟩)
        change (tensorChainMap gB (KChainMap.id C)).f (Int.ofNat (m' + 1) - 1)
            ((tensorComplex B₁ C).objEq e gx₁) = (tensorComplex B₂ C).objEq e gx₂
        refine (KChainMap.f_objEq (tensorChainMap gB (KChainMap.id C)) e gx₁).trans
          (congrArg ((tensorComplex B₂ C).objEq e) ?_)
        funext p' q h
        have hmap2 : TensorProduct.map (gB.f (Int.ofNat p'))
              (LinearMap.id : C.obj (Int.ofNat q) →ₗ[K] C.obj (Int.ofNat q)) ∘ₗ
            TensorProduct.map (projB₁ p') LinearMap.id =
          TensorProduct.map (projB₂ p') LinearMap.id ∘ₗ
            TensorProduct.map ((KComplex.fibMap gA gB hsq).f (Int.ofNat (p' + 1))) LinearMap.id := by
          refine TensorProduct.ext' fun z c => ?_
          change gB.f (Int.ofNat p') (B₁.objEq _ z.2) ⊗ₜ[K] c =
            B₂.objEq _ (gB.f (Int.ofNat (p' + 1) - 1) z.2) ⊗ₜ[K] c
          rw [KChainMap.f_objEq gB _ z.2]
        exact LinearMap.congr_fun hmap2 (x (p' + 1) q ⟨by have := h.down; omega⟩)

end TwoOfThree

section FieldExcision

variable {K : Type u} [Field K]

/-- **Tensor-side excision (left factor):** if `fibMap s s₁ : Fib(r) → Fib(r')` is a quasi-iso,
then so is `fibMap (s ⊗ id_C) (s₁ ⊗ id_C) : Fib(r ⊗ id_C) → Fib(r' ⊗ id_C)`. -/
theorem tensor_excision_left {A A₁ A₂ A₁₂ C : KComplex.{u, v} K}
    {r : KChainMap A A₁} {r' : KChainMap A₂ A₁₂} {s : KChainMap A A₂} {s₁ : KChainMap A₁ A₁₂}
    (h : r'.comp s = s₁.comp r)
    (hA : A.IsNatSupported) (hA₁ : A₁.IsNatSupported) (hA₂ : A₂.IsNatSupported)
    (hA₁₂ : A₁₂.IsNatSupported) (hC : C.IsNatSupported)
    (h' : (tensorChainMap r' (KChainMap.id C)).comp (tensorChainMap s (KChainMap.id C)) =
      (tensorChainMap s₁ (KChainMap.id C)).comp (tensorChainMap r (KChainMap.id C)))
    (hex : (KComplex.fibMap s s₁ h).IsQuasiIso) :
    (KComplex.fibMap (tensorChainMap s (KChainMap.id C)) (tensorChainMap s₁ (KChainMap.id C))
      h').IsQuasiIso := by
  have hnat := tensorFibMap_natural (C := C) s s₁ h hA₁ hA₁₂ h'
  have hR : ((tensorFibMap (C := C) r' hA₁₂).comp
      (tensorChainMap (KComplex.fibMap s s₁ h) (KChainMap.id C))).IsQuasiIso :=
    (tensorFibMap_isQuasiIso r' hA₁₂).comp
      (tensorChainMap_isQuasiIso (KComplex.fib_isNatSupported r hA hA₁) hC
        (KComplex.fib_isNatSupported r' hA₂ hA₁₂) hC hex (fun n => by
          rw [KChainMap.mapH_id]; exact Function.bijective_id))
  rw [← hnat] at hR
  exact KChainMap.isQuasiIso_of_comp_right hR (tensorFibMap_isQuasiIso r hA₁)

/-- **Tensor-side excision (right factor)**, via `tensorSwap`. -/
theorem tensor_excision_right {A A₁ A₂ A₁₂ C : KComplex.{u, v} K}
    {r : KChainMap A A₁} {r' : KChainMap A₂ A₁₂} {s : KChainMap A A₂} {s₁ : KChainMap A₁ A₁₂}
    (h : r'.comp s = s₁.comp r)
    (hA : A.IsNatSupported) (hA₁ : A₁.IsNatSupported) (hA₂ : A₂.IsNatSupported)
    (hA₁₂ : A₁₂.IsNatSupported) (hC : C.IsNatSupported)
    (h' : (tensorChainMap (KChainMap.id C) r').comp (tensorChainMap (KChainMap.id C) s) =
      (tensorChainMap (KChainMap.id C) s₁).comp (tensorChainMap (KChainMap.id C) r))
    (hex : (KComplex.fibMap s s₁ h).IsQuasiIso) :
    (KComplex.fibMap (tensorChainMap (KChainMap.id C) s) (tensorChainMap (KChainMap.id C) s₁)
      h').IsQuasiIso := by
  have hL : (tensorChainMap r' (KChainMap.id C)).comp (tensorChainMap s (KChainMap.id C)) =
      (tensorChainMap s₁ (KChainMap.id C)).comp (tensorChainMap r (KChainMap.id C)) := by
    rw [← tensorChainMap_comp, ← tensorChainMap_comp, h]
  have hexL := tensor_excision_left (C := C) h hA hA₁ hA₂ hA₁₂ hC hL hex
  have hsw1 : (tensorChainMap r (KChainMap.id C)).comp (tensorSwap C A) =
      (tensorSwap C A₁).comp (tensorChainMap (KChainMap.id C) r) :=
    (tensorSwap_natural (KChainMap.id C) r).symm
  have hsw2 : (tensorChainMap r' (KChainMap.id C)).comp (tensorSwap C A₂) =
      (tensorSwap C A₁₂).comp (tensorChainMap (KChainMap.id C) r') :=
    (tensorSwap_natural (KChainMap.id C) r').symm
  have hF1 := KComplex.fibMap_isQuasiIso (tensorSwap C A) (tensorSwap C A₁) hsw1
    (tensorSwap_isQuasiIso C A) (tensorSwap_isQuasiIso C A₁)
  have hF2 := KComplex.fibMap_isQuasiIso (tensorSwap C A₂) (tensorSwap C A₁₂) hsw2
    (tensorSwap_isQuasiIso C A₂) (tensorSwap_isQuasiIso C A₁₂)
  have hsq : (KComplex.fibMap (tensorChainMap s (KChainMap.id C))
        (tensorChainMap s₁ (KChainMap.id C)) hL).comp
        (KComplex.fibMap (tensorSwap C A) (tensorSwap C A₁) hsw1) =
      (KComplex.fibMap (tensorSwap C A₂) (tensorSwap C A₁₂) hsw2).comp
        (KComplex.fibMap (tensorChainMap (KChainMap.id C) s)
          (tensorChainMap (KChainMap.id C) s₁) h') := by
    apply KChainMap.ext; intro n
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · exact LinearMap.congr_fun
        (congrArg (fun φ => KChainMap.f φ n) (tensorSwap_natural (KChainMap.id C) s).symm) p.1
    · exact LinearMap.congr_fun
        (congrArg (fun φ => KChainMap.f φ (n - 1)) (tensorSwap_natural (KChainMap.id C) s₁).symm) p.2
  have htop : ((KComplex.fibMap (tensorChainMap s (KChainMap.id C))
        (tensorChainMap s₁ (KChainMap.id C)) hL).comp
        (KComplex.fibMap (tensorSwap C A) (tensorSwap C A₁) hsw1)).IsQuasiIso :=
    hexL.comp hF1
  rw [hsq] at htop
  exact KChainMap.isQuasiIso_of_comp_left htop hF2

end FieldExcision

end HodgeComputer.CechDeRham

end

universe u v

theorem solution : HodgeComputer.CechDeRham.KunnethMayerVietorisBundle.{u, v} where
  isQuasiIso_of_comp_left := @HodgeComputer.CechDeRham.KChainMap.isQuasiIso_of_comp_left.{u, v}
  isQuasiIso_of_comp_right := @HodgeComputer.CechDeRham.KChainMap.isQuasiIso_of_comp_right.{u, v}
  isQuasiIso_of_square := @HodgeComputer.CechDeRham.KChainMap.isQuasiIso_of_square.{u, v}
  isQuasiIso_of_mv := @HodgeComputer.CechDeRham.KChainMap.isQuasiIso_of_mv.{u, v}
  tensorSwap_isQuasiIso := @HodgeComputer.CechDeRham.tensorSwap_isQuasiIso.{u, v}
  f_objEq := @HodgeComputer.CechDeRham.KChainMap.f_objEq.{u, v}
  tensorFibMap_natural := @HodgeComputer.CechDeRham.tensorFibMap_natural.{u, v}
  tensor_excision_left := @HodgeComputer.CechDeRham.tensor_excision_left.{u, v}
  tensor_excision_right := @HodgeComputer.CechDeRham.tensor_excision_right.{u, v}
