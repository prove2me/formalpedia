-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.kunnethAlgebra_tensorFib_qi
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:15:57.843156+00:00
-- url     : https://prove2.me/submissions/bc1bdf96-1f49-4a88-9ab9-83d7cd035c0c

import Definitions.hex_b2.hex_7e.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebraFib

set_option autoImplicit false

noncomputable section

open TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

section TensorFibQIProof

variable {K : Type u} [CommRing K]

lemma tensorFibMap_isQuasiIso {A B C : KComplex.{u, v} K} (f : KChainMap A B)
    (hB : B.IsNatSupported) :
    (tensorFibMap (C := C) f hB).IsQuasiIso := by
  intro n
  -- Prove degreewise bijectivity directly (hence bijective on cohomology!):
  suffices hbij : ∀ k : ℤ, Function.Bijective ((tensorFibMap (C := C) f hB).f k) by
    let inv : KChainMap (KComplex.fib (tensorChainMap f (KChainMap.id C)))
        (tensorComplex (KComplex.fib f) C) :=
      { f := fun k => (LinearEquiv.ofBijective _ (hbij k)).symm.toLinearMap
        comm := fun k => LinearMap.ext fun y => by
          apply (hbij (k + 1)).1
          have h1 := (tensorFibMap (C := C) f hB).comm_apply k ((LinearEquiv.ofBijective _ (hbij k)).symm y)
          have h2 : (tensorFibMap (C := C) f hB).f k ((LinearEquiv.ofBijective _ (hbij k)).symm y) = y :=
            (LinearEquiv.ofBijective _ (hbij k)).apply_symm_apply y
          have h3 : (tensorFibMap (C := C) f hB).f (k + 1)
              ((LinearEquiv.ofBijective _ (hbij (k + 1))).symm
                ((KComplex.fib (tensorChainMap f (KChainMap.id C))).d k y)) =
              (KComplex.fib (tensorChainMap f (KChainMap.id C))).d k y :=
            (LinearEquiv.ofBijective _ (hbij (k + 1))).apply_symm_apply _
          change (tensorFibMap (C := C) f hB).f (k + 1)
              ((tensorComplex (KComplex.fib f) C).d k ((LinearEquiv.ofBijective _ (hbij k)).symm y)) =
            (tensorFibMap (C := C) f hB).f (k + 1)
              ((LinearEquiv.ofBijective _ (hbij (k + 1))).symm
                ((KComplex.fib (tensorChainMap f (KChainMap.id C))).d k y))
          rw [← h1, h2, h3] }
    have hL : inv.comp (tensorFibMap (C := C) f hB) = KChainMap.id _ := by
      apply KChainMap.ext; intro k; refine LinearMap.ext fun x => ?_
      exact (LinearEquiv.ofBijective _ (hbij k)).symm_apply_apply x
    have hR : (tensorFibMap (C := C) f hB).comp inv = KChainMap.id _ := by
      apply KChainMap.ext; intro k; refine LinearMap.ext fun y => ?_
      exact (LinearEquiv.ofBijective _ (hbij k)).apply_symm_apply y
    exact ⟨Function.LeftInverse.injective (g := inv.mapH n) fun x => by
        have := LinearMap.congr_fun (KChainMap.mapH_comp inv (tensorFibMap (C := C) f hB) n).symm x
        rw [hL, KChainMap.mapH_id] at this; exact this,
      Function.RightInverse.surjective (g := inv.mapH n) fun y => by
        have := LinearMap.congr_fun (KChainMap.mapH_comp (tensorFibMap (C := C) f hB) inv n).symm y
        rw [hR, KChainMap.mapH_id] at this; exact this⟩
  intro k
  cases k with
  | negSucc j =>
    have h1 : Subsingleton ((tensorComplex (KComplex.fib f) C).obj (Int.negSucc j)) :=
      inferInstanceAs (Subsingleton PUnit)
    have h2 : Subsingleton ((KComplex.fib (tensorChainMap f (KChainMap.id C))).obj (Int.negSucc j)) :=
      KComplex.fib_isNatSupported _ (tensorComplex_isNatSupported A C) (tensorComplex_isNatSupported B C) j
    refine ⟨fun _ _ _ => @Subsingleton.elim _ h1 _ _,
            fun _ => ⟨PUnit.unit, @Subsingleton.elim _ h2 _ _⟩⟩
  | ofNat m =>
    -- Explicit inverse on `(A ⊗ C)^m × (B ⊗ C)^{m-1} → (Fib f ⊗ C)^m`!
    let projA : ∀ p : ℕ, (KComplex.fib f).obj (Int.ofNat p) →ₗ[K] A.obj (Int.ofNat p) :=
      fun p => LinearMap.fst K _ _
    let projB : ∀ p' : ℕ, (KComplex.fib f).obj (Int.ofNat (p' + 1)) →ₗ[K] B.obj (Int.ofNat p') :=
      fun p' => (B.objEq (show Int.ofNat (p' + 1) - 1 = Int.ofNat p' by
        change (p' + 1 : ℤ) - 1 = p'; omega)).toLinearMap.comp (LinearMap.snd K _ _)
    let inclA : ∀ p : ℕ, A.obj (Int.ofNat p) →ₗ[K] (KComplex.fib f).obj (Int.ofNat p) :=
      fun p => LinearMap.inl K _ _
    let inclB : ∀ p' : ℕ, B.obj (Int.ofNat p') →ₗ[K] (KComplex.fib f).obj (Int.ofNat (p' + 1)) :=
      fun p' => (LinearMap.inr K _ _).comp
        (B.objEq (show Int.ofNat p' = Int.ofNat (p' + 1) - 1 by
          change (p' : ℤ) = (p' + 1 : ℤ) - 1; omega)).toLinearMap
    let invFun : (KComplex.fib (tensorChainMap f (KChainMap.id C))).obj (Int.ofNat m) →
        (tensorBicomplex (KComplex.fib f) C).totObj m := fun xy p q h =>
      match p, h with
      | 0, h => TensorProduct.map (inclA 0) LinearMap.id (xy.1 0 q h)
      | p' + 1, h =>
        match m, h with
        | 0, h => absurd h.down (by omega)
        | m' + 1, h =>
          let yB : (tensorBicomplex B C).totObj m' :=
            (tensorComplex B C).objEq (show Int.ofNat (m' + 1) - 1 = Int.ofNat m' by
              change (m' + 1 : ℤ) - 1 = m'; omega) xy.2
          TensorProduct.map (inclA (p' + 1)) LinearMap.id (xy.1 (p' + 1) q h) +
          TensorProduct.map (inclB p') LinearMap.id (yB p' q ⟨by have := h.down; omega⟩)
    refine ⟨Function.LeftInverse.injective (g := invFun) fun (x : (tensorBicomplex (KComplex.fib f) C).totObj m) => ?_,
            Function.RightInverse.surjective (g := invFun) fun xy => ?_⟩
    · funext p q h
      cases p with
      | zero =>
        change TensorProduct.map (inclA 0) LinearMap.id
            (TensorProduct.map (projA 0) LinearMap.id (x 0 q h)) = x 0 q h
        generalize x 0 q h = v
        induction v using TensorProduct.inductionOn with
        | tmul z c =>
          rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
          congr 1
          refine Prod.ext rfl ?_
          have hsub : Subsingleton (B.obj (Int.ofNat 0 - 1)) := by
            have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
            rw [this]; exact hB 0
          exact @Subsingleton.elim _ hsub _ _
        | add v₁ v₂ h1 h2 => rw [map_add, map_add, h1, h2]
      | succ p' =>
        cases m with
        | zero => exact absurd h.down (by omega)
        | succ m' =>
          have hcompBC : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : (tensorComplex B C).obj i),
              (tensorComplex B C).objEq h2 ((tensorComplex B C).objEq h1 v) = v := by
            intro i j h1 h2 v; subst h1; rfl
          let xC : (tensorComplex (KComplex.fib f) C).obj (Int.ofNat (m' + 1)) := x
          have hyB : (tensorComplex B C).objEq (show Int.ofNat (m' + 1) - 1 = Int.ofNat m' by
              change (m' + 1 : ℤ) - 1 = m'; omega) (((tensorFibMap (C := C) f hB).f (Int.ofNat (m' + 1)) xC).2) =
              (fun a b hab => TensorProduct.map (projB a) LinearMap.id
                (x (a + 1) b ⟨by have := hab.down; omega⟩) : (tensorBicomplex B C).totObj m') :=
            hcompBC (Int.ofNat m') (Int.ofNat (m' + 1) - 1) _ _ _
          change TensorProduct.map (inclA (p' + 1)) LinearMap.id
              (TensorProduct.map (projA (p' + 1)) LinearMap.id (x (p' + 1) q h)) +
            TensorProduct.map (inclB p') LinearMap.id
              (((tensorComplex B C).objEq (show Int.ofNat (m' + 1) - 1 = Int.ofNat m' by
                change (m' + 1 : ℤ) - 1 = m'; omega) (((tensorFibMap (C := C) f hB).f (Int.ofNat (m' + 1)) xC).2))
                p' q ⟨by have := h.down; omega⟩) = x (p' + 1) q h
          rw [hyB]
          dsimp only
          generalize x (p' + 1) q h = v
          induction v using TensorProduct.inductionOn with
          | tmul z c =>
            rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
                TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply,
                ← TensorProduct.add_tmul]
            congr 1
            refine Prod.ext (add_zero z.1) ?_
            have hcompB : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : B.obj i),
                B.objEq h2 (B.objEq h1 v) = v := by intro i j h1 h2 v; subst h1; rfl
            change 0 + B.objEq _ (B.objEq _ z.2) = z.2
            rw [zero_add, hcompB (Int.ofNat (p' + 1) - 1) (Int.ofNat p')]
          | add v₁ v₂ h1 h2 =>
            rw [map_add, map_add, map_add, map_add]
            calc _ = (TensorProduct.map (inclA (p' + 1)) LinearMap.id
                    (TensorProduct.map (projA (p' + 1)) LinearMap.id v₁) +
                  TensorProduct.map (inclB p') LinearMap.id
                    (TensorProduct.map (projB p') LinearMap.id v₁)) +
                (TensorProduct.map (inclA (p' + 1)) LinearMap.id
                    (TensorProduct.map (projA (p' + 1)) LinearMap.id v₂) +
                  TensorProduct.map (inclB p') LinearMap.id
                    (TensorProduct.map (projB p') LinearMap.id v₂)) := by abel
              _ = v₁ + v₂ := by rw [h1, h2]
    · let xy1 : (tensorBicomplex A C).totObj m := xy.1
      refine Prod.ext ?_ ?_
      · funext p q h
        cases p with
        | zero =>
          change TensorProduct.map (projA 0) LinearMap.id
              (TensorProduct.map (inclA 0) LinearMap.id (xy1 0 q h)) = xy1 0 q h
          generalize xy1 0 q h = v
          induction v using TensorProduct.inductionOn with
          | tmul a c =>
            rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
            rfl
          | add v₁ v₂ h1 h2 => rw [map_add, map_add, h1, h2]
        | succ p' =>
          cases m with
          | zero => exact absurd h.down (by omega)
          | succ m' =>
            let yB : (tensorBicomplex B C).totObj m' :=
              (tensorComplex B C).objEq (show Int.ofNat (m' + 1) - 1 = Int.ofNat m' by
                change (m' + 1 : ℤ) - 1 = m'; omega) xy.2
            change TensorProduct.map (projA (p' + 1)) LinearMap.id
                (TensorProduct.map (inclA (p' + 1)) LinearMap.id (xy1 (p' + 1) q h) +
                 TensorProduct.map (inclB p') LinearMap.id (yB p' q ⟨by have := h.down; omega⟩)) = xy1 (p' + 1) q h
            rw [map_add (TensorProduct.map (projA (p' + 1)) LinearMap.id)]
            have h1 : ∀ (v : A.obj (Int.ofNat (p' + 1)) ⊗[K] C.obj (Int.ofNat q)),
                TensorProduct.map (projA (p' + 1)) LinearMap.id
                  (TensorProduct.map (inclA (p' + 1)) LinearMap.id v) = v := by
              intro v
              induction v using TensorProduct.inductionOn with
              | tmul a c =>
                rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
                rfl
              | add v₁ v₂ ha hb => rw [map_add, map_add, ha, hb]
            have h2 : ∀ (v : B.obj (Int.ofNat p') ⊗[K] C.obj (Int.ofNat q)),
                TensorProduct.map (projA (p' + 1)) LinearMap.id
                  (TensorProduct.map (inclB p') LinearMap.id v) = 0 := by
              intro v
              induction v using TensorProduct.inductionOn with
              | tmul b c =>
                rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
                exact TensorProduct.zero_tmul _ _
              | add v₁ v₂ ha hb => rw [map_add, map_add, ha, hb, add_zero]
            rw [h1, h2, add_zero]
      · cases m with
        | zero =>
          have hsub : Subsingleton ((tensorComplex B C).obj (Int.ofNat 0 - 1)) := by
            have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
            rw [this]; exact inferInstanceAs (Subsingleton PUnit)
          exact @Subsingleton.elim _ hsub _ _
        | succ m' =>
          apply ((tensorComplex B C).objEq (show Int.ofNat (m' + 1) - 1 = Int.ofNat m' by
            change (m' + 1 : ℤ) - 1 = m'; omega)).injective
          have hcompBC : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : (tensorComplex B C).obj i),
              (tensorComplex B C).objEq h2 ((tensorComplex B C).objEq h1 v) = v := by
            intro i j h1 h2 v; subst h1; rfl
          let yB : (tensorComplex B C).obj (Int.ofNat m') :=
            (tensorComplex B C).objEq (show Int.ofNat (m' + 1) - 1 = Int.ofNat m' by
              change (m' + 1 : ℤ) - 1 = m'; omega) xy.2
          have hLHS : (tensorComplex B C).objEq (show Int.ofNat (m' + 1) - 1 = Int.ofNat m' by
              change (m' + 1 : ℤ) - 1 = m'; omega) (((tensorFibMap (C := C) f hB).f (Int.ofNat (m' + 1)) (invFun xy)).2) =
              (fun p' q h => TensorProduct.map (projB p') LinearMap.id
                (invFun xy (p' + 1) q ⟨by have := h.down; omega⟩) : (tensorComplex B C).obj (Int.ofNat m')) :=
            hcompBC (Int.ofNat m') (Int.ofNat (m' + 1) - 1) _ _ _
          change (tensorComplex B C).objEq _ (((tensorFibMap (C := C) f hB).f (Int.ofNat (m' + 1)) (invFun xy)).2) = yB
          rw [hLHS]
          funext p' q h
          change TensorProduct.map (projB p') LinearMap.id
              (TensorProduct.map (inclA (p' + 1)) LinearMap.id (xy1 (p' + 1) q ⟨by have := h.down; omega⟩) +
               TensorProduct.map (inclB p') LinearMap.id (yB p' q h)) = yB p' q h
          rw [map_add (TensorProduct.map (projB p') LinearMap.id)]
          have h1 : ∀ (v : A.obj (Int.ofNat (p' + 1)) ⊗[K] C.obj (Int.ofNat q)),
              TensorProduct.map (projB p') LinearMap.id
                (TensorProduct.map (inclA (p' + 1)) LinearMap.id v) = 0 := by
            intro v
            induction v using TensorProduct.inductionOn with
            | tmul a c =>
              rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
              have h0 : projB p' (inclA (p' + 1) a) = 0 := map_zero (B.objEq _)
              rw [h0, TensorProduct.zero_tmul]
            | add v₁ v₂ ha hb => rw [map_add, map_add, ha, hb, add_zero]
          have h2 : ∀ (v : B.obj (Int.ofNat p') ⊗[K] C.obj (Int.ofNat q)),
              TensorProduct.map (projB p') LinearMap.id
                (TensorProduct.map (inclB p') LinearMap.id v) = v := by
            intro v
            induction v using TensorProduct.inductionOn with
            | tmul b c =>
              rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
              congr 1
              have hcompB : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : B.obj i),
                  B.objEq h2 (B.objEq h1 v) = v := by intro i j h1 h2 v; subst h1; rfl
              exact hcompB (Int.ofNat p') (Int.ofNat (p' + 1) - 1) _ _ b
            | add v₁ v₂ ha hb => rw [map_add, map_add, ha, hb]
          rw [h1, h2, zero_add]

end TensorFibQIProof

end HodgeComputer.CechDeRham

end

universe u v

theorem solution {K : Type u} [CommRing K] {A B C : HodgeComputer.CechDeRham.KComplex.{u, v} K}
    (f : HodgeComputer.CechDeRham.KChainMap A B) (hB : B.IsNatSupported) :
    (HodgeComputer.CechDeRham.tensorFibMap (C := C) f hB).IsQuasiIso :=
  HodgeComputer.CechDeRham.tensorFibMap_isQuasiIso.{u, v} (C := C) f hB
