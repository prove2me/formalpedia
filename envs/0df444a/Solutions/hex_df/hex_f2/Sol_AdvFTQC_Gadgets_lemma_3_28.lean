-- Prove2me | solution 1 for AdvFTQC.Gadgets.lemma_3_28
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:53:01.921843+00:00
-- url     : https://prove2.me/submissions/aee5060c-9163-46bd-884d-4cc84aa14b10

import Mathlib
import Definitions.hex_ad.hex_b8.Def_AdvFTQC_Gadgets_FaultTolerance

open scoped BigOperators Matrix

open AdvFTQC.Gadgets

section RunL
variable {ι V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (H : ι → W →ₗ[ℂ] V →ₗ[ℂ] V)

def runL (l : List ι) (Fa : ι → W) (x : V) : V := l.foldl (fun X t => H t (Fa t) X) x

lemma runL_cons (s : ι) (l : List ι) (Fa : ι → W) (x : V) :
    runL H (s :: l) Fa x = runL H l Fa (H s (Fa s) x) := rfl

lemma runL_add (l : List ι) (Fa : ι → W) (x y : V) :
    runL H l Fa (x + y) = runL H l Fa x + runL H l Fa y := by
  induction l generalizing x y with
  | nil => rfl
  | cons s l ih => rw [runL_cons, runL_cons, runL_cons, map_add, ih]

lemma runL_smul (l : List ι) (Fa : ι → W) (c : ℂ) (x : V) :
    runL H l Fa (c • x) = c • runL H l Fa x := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => rw [runL_cons, runL_cons, map_smul, ih]

lemma runL_zero (l : List ι) (Fa : ι → W) : runL H l Fa 0 = 0 := by
  have := runL_smul H l Fa 0 0
  simpa using this

lemma runL_congr (l : List ι) (Fa Fb : ι → W) (h : ∀ t ∈ l, Fa t = Fb t) (x : V) :
    runL H l Fa x = runL H l Fb x := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    rw [runL_cons, runL_cons, h s (by simp)]
    exact ih (fun t ht => h t (by simp [ht])) _

lemma runL_update_add [DecidableEq ι] (l : List ι) (hl : l.Nodup) (t : ι) (ht : t ∈ l)
    (Fa : ι → W) (a b : W) (x : V) :
    runL H l (Function.update Fa t (a + b)) x =
      runL H l (Function.update Fa t a) x + runL H l (Function.update Fa t b) x := by
  induction l generalizing x with
  | nil => simp at ht
  | cons s l ih =>
    rw [List.nodup_cons] at hl
    rw [runL_cons, runL_cons, runL_cons]
    by_cases hst : s = t
    · subst hst
      simp only [Function.update_self]
      rw [map_add, LinearMap.add_apply, runL_add]
      have key : ∀ v : W, runL H l (Function.update Fa s v) = runL H l Fa := by
        intro v; funext y
        apply runL_congr
        intro u hu
        rw [Function.update_of_ne (by rintro rfl; exact hl.1 hu)]
      rw [key, key, key]
    · have ht' : t ∈ l := by
        rcases List.mem_cons.mp ht with h | h
        · exact absurd h.symm hst
        · exact h
      rw [Function.update_of_ne hst, Function.update_of_ne hst, Function.update_of_ne hst]
      exact ih hl.2 ht' _

lemma runL_update_smul [DecidableEq ι] (l : List ι) (hl : l.Nodup) (t : ι) (ht : t ∈ l)
    (Fa : ι → W) (c : ℂ) (a : W) (x : V) :
    runL H l (Function.update Fa t (c • a)) x = c • runL H l (Function.update Fa t a) x := by
  induction l generalizing x with
  | nil => simp at ht
  | cons s l ih =>
    rw [List.nodup_cons] at hl
    rw [runL_cons, runL_cons]
    by_cases hst : s = t
    · subst hst
      simp only [Function.update_self]
      rw [map_smul, LinearMap.smul_apply, runL_smul]
      have key : ∀ v : W, runL H l (Function.update Fa s v) = runL H l Fa := by
        intro v; funext y
        apply runL_congr
        intro u hu
        rw [Function.update_of_ne (by rintro rfl; exact hl.1 hu)]
      rw [key, key]
    · have ht' : t ∈ l := by
        rcases List.mem_cons.mp ht with h | h
        · exact absurd h.symm hst
        · exact h
      rw [Function.update_of_ne hst, Function.update_of_ne hst]
      exact ih hl.2 ht' _

def runML [Fintype ι] (l : List ι) (hl : l.Nodup) (hall : ∀ t, t ∈ l) (x : V) :
    MultilinearMap ℂ (fun _ : ι => W) V where
  toFun Fa := runL H l Fa x
  map_update_add' Fa t a b := runL_update_add H l hl t (hall t) Fa a b x
  map_update_smul' Fa t c a := runL_update_smul H l hl t (hall t) Fa c a x

end RunL

section Lin
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma tensorId_add' {X Y : Type} [Fintype X] [DecidableEq X] (O₁ O₂ : SupOp F X Y)
    (L : Type) [Fintype L] [DecidableEq L] (A : Op F (X ⊕ L)) :
    tensorId (O₁ + O₂) L A = tensorId O₁ L A + tensorId O₂ L A := by
  ext y y'
  simp [tensorId, supSum, ofLiouville, liouville, add_mul, Finset.sum_add_distrib]

lemma tensorId_smul' {X Y : Type} [Fintype X] [DecidableEq X] (c : ℂ) (O : SupOp F X Y)
    (L : Type) [Fintype L] [DecidableEq L] (A : Op F (X ⊕ L)) :
    tensorId (c • O) L A = c • tensorId O L A := by
  ext y y'
  simp [tensorId, supSum, ofLiouville, liouville, Finset.mul_sum, mul_assoc]

lemma ptraceTo_add {N O : Type} [Fintype N] [DecidableEq N] (e : O ↪ N) (A B : Op F N) :
    ptraceTo e (A + B) = ptraceTo e A + ptraceTo e B := by
  ext a a'
  simp only [ptraceTo, Matrix.of_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y' _ => ?_
  split_ifs <;> simp

lemma ptraceTo_smul {N O : Type} [Fintype N] [DecidableEq N] (e : O ↪ N) (c : ℂ) (A : Op F N) :
    ptraceTo e (c • A) = c • ptraceTo e A := by
  ext a a'
  simp only [ptraceTo, Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun y' _ => ?_
  split_ifs <;> simp

lemma embedZero_add {I N : Type} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N] (e : I ↪ N) (A B : Op F I) :
    embedZero e (A + B) = embedZero e A + embedZero e B := by
  ext y y'; simp only [embedZero, Matrix.of_apply, Matrix.add_apply]; ring

lemma embedZero_smul {I N : Type} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N] (e : I ↪ N) (c : ℂ) (A : Op F I) :
    embedZero e (c • A) = c • embedZero e A := by
  ext y y'; simp only [embedZero, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring

variable {N I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

noncomputable def stepH (Q : Circuit F N I O M T) (ζ : M → ℂ) (L : Type) [Fintype L]
    [DecidableEq L] (t : Fin T) :
    SupOp F N N →ₗ[ℂ] Op F (N ⊕ L) →ₗ[ℂ] Op F (N ⊕ L) :=
  LinearMap.mk₂ ℂ (fun Fo X => tensorId Fo L (tensorId (Q.step t ζ) L X))
    (fun a b X => tensorId_add' a b L _)
    (fun c a X => tensorId_smul' c a L _)
    (fun a X Y => by rw [map_add, map_add])
    (fun c a X => by rw [map_smul, map_smul])

lemma cr_eq (Q : Circuit F N I O M T) (Fa : Fin T → SupOp F N N) (ζ : M → ℂ) (L : Type)
    [Fintype L] [DecidableEq L] (σ : Op F (I ⊕ L)) :
    Q.corruptedRun Fa ζ L σ = ptraceTo (Q.outE.sumMap (Function.Embedding.refl L))
      (runL (stepH Q ζ L) (List.finRange T) Fa
        (embedZero (Q.inE.sumMap (Function.Embedding.refl L)) σ)) := rfl

lemma cr_add (Q : Circuit F N I O M T) (Fa : Fin T → SupOp F N N) (ζ : M → ℂ) (L : Type)
    [Fintype L] [DecidableEq L] (σ τ : Op F (I ⊕ L)) :
    Q.corruptedRun Fa ζ L (σ + τ) = Q.corruptedRun Fa ζ L σ + Q.corruptedRun Fa ζ L τ := by
  rw [cr_eq, cr_eq, cr_eq, embedZero_add, runL_add, ptraceTo_add]

lemma cr_smul (Q : Circuit F N I O M T) (Fa : Fin T → SupOp F N N) (ζ : M → ℂ) (L : Type)
    [Fintype L] [DecidableEq L] (c : ℂ) (σ : Op F (I ⊕ L)) :
    Q.corruptedRun Fa ζ L (c • σ) = c • Q.corruptedRun Fa ζ L σ := by
  rw [cr_eq, cr_eq, embedZero_smul, runL_smul, ptraceTo_smul]

lemma cr_zero (Q : Circuit F N I O M T) (Fa : Fin T → SupOp F N N) (ζ : M → ℂ) (L : Type)
    [Fintype L] [DecidableEq L] :
    Q.corruptedRun Fa ζ L 0 = 0 := by
  simpa using cr_smul Q Fa ζ L 0 0

lemma cr_expand (Q : Circuit F N I O M T) (ζ : M → ℂ) (L : Type)
    [Fintype L] [DecidableEq L] (σ : Op F (I ⊕ L)) (m : Fin T → ℕ) (α : ∀ t, Fin (m t) → ℂ)
    (P : ∀ t, Fin (m t) → SupOp F N N) :
    Q.corruptedRun (fun t => ∑ i, α t i • P t i) ζ L σ =
      ∑ r : (∀ t, Fin (m t)), (∏ t, α t (r t)) • Q.corruptedRun (fun t => P t (r t)) ζ L σ := by
  let Φ := runML (stepH Q ζ L) (List.finRange T) (List.nodup_finRange T)
    (fun t => List.mem_finRange t) (embedZero (Q.inE.sumMap (Function.Embedding.refl L)) σ)
  have h1 : ∀ Fa, Q.corruptedRun Fa ζ L σ =
      ptraceTo (Q.outE.sumMap (Function.Embedding.refl L)) (Φ Fa) := fun Fa => rfl
  rw [h1]
  have h2 := Φ.map_sum (fun t i => α t i • P t i)
  rw [h2]
  have hpt : ∀ (s : Finset (∀ t, Fin (m t))) (g : (∀ t, Fin (m t)) → Op F (N ⊕ L)),
      ptraceTo (Q.outE.sumMap (Function.Embedding.refl L)) (∑ r ∈ s, g r) =
        ∑ r ∈ s, ptraceTo (Q.outE.sumMap (Function.Embedding.refl L)) (g r) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simpa using ptraceTo_smul (Q.outE.sumMap (Function.Embedding.refl L)) 0 0
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ptraceTo_add, ih]
  rw [hpt]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Φ.map_smul_univ (fun t => α t (r t)) (fun t => P t (r t)), ptraceTo_smul, h1]

end Lin

section Main
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Property: a decomposition into deviations. -/
def DecompP {O Kin Kout K'out : Type} [Fintype O] [DecidableEq O] [Fintype Kin] [DecidableEq Kin]
    [Fintype Kout] [DecidableEq Kout] [Fintype K'out] [DecidableEq K'out]
    (Dout : DecoratedCode F O Kout K'out) (Ob : Set (SupOp F Kin Kout)) (ℓ : ℕ)
    (ρ : Op F (Kin ⊕ Fin ℓ)) (X : Op F (O ⊕ Fin ℓ)) : Prop :=
  ∃ (r : ℕ) (σs : Fin r → Op F (O ⊕ Fin ℓ)) (Ls : Fin r → SupOp F Kin Kin),
    X = ∑ j, σs j ∧
    ∀ j, IsDev (extBad Dout.E (Fin ℓ))
      (Dout.encSet (Fin ℓ) (logicalImage (compRight Ob (Ls j)) (Fin ℓ) ρ)) (σs j)

lemma DecompP_zero {O Kin Kout K'out : Type} [Fintype O] [DecidableEq O] [Fintype Kin]
    [DecidableEq Kin] [Fintype Kout] [DecidableEq Kout] [Fintype K'out] [DecidableEq K'out]
    (Dout : DecoratedCode F O Kout K'out) (Ob : Set (SupOp F Kin Kout)) (ℓ : ℕ)
    (ρ : Op F (Kin ⊕ Fin ℓ)) : DecompP Dout Ob ℓ ρ 0 :=
  ⟨0, Fin.elim0, Fin.elim0, by simp, fun j => Fin.elim0 j⟩

lemma DecompP_add {O Kin Kout K'out : Type} [Fintype O] [DecidableEq O] [Fintype Kin]
    [DecidableEq Kin] [Fintype Kout] [DecidableEq Kout] [Fintype K'out] [DecidableEq K'out]
    (Dout : DecoratedCode F O Kout K'out) (Ob : Set (SupOp F Kin Kout)) (ℓ : ℕ)
    (ρ : Op F (Kin ⊕ Fin ℓ)) (X Y : Op F (O ⊕ Fin ℓ)) (hX : DecompP Dout Ob ℓ ρ X)
    (hY : DecompP Dout Ob ℓ ρ Y) : DecompP Dout Ob ℓ ρ (X + Y) := by
  obtain ⟨r1, s1, L1, e1, h1⟩ := hX
  obtain ⟨r2, s2, L2, e2, h2⟩ := hY
  refine ⟨r1 + r2, Fin.append s1 s2, Fin.append L1 L2, ?_, ?_⟩
  · rw [Fin.sum_univ_add, e1, e2]; simp
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using h1 i
    · simpa using h2 i

lemma DecompP_smul {O Kin Kout K'out : Type} [Fintype O] [DecidableEq O] [Fintype Kin]
    [DecidableEq Kin] [Fintype Kout] [DecidableEq Kout] [Fintype K'out] [DecidableEq K'out]
    (Dout : DecoratedCode F O Kout K'out) (Ob : Set (SupOp F Kin Kout)) (ℓ : ℕ)
    (ρ : Op F (Kin ⊕ Fin ℓ)) (c : ℂ) (X : Op F (O ⊕ Fin ℓ)) (hX : DecompP Dout Ob ℓ ρ X) :
    DecompP Dout Ob ℓ ρ (c • X) := by
  obtain ⟨r1, s1, L1, e1, h1⟩ := hX
  refine ⟨r1, fun j => c • s1 j, L1, ?_, fun j => Submodule.smul_mem _ c (h1 j)⟩
  rw [e1, Finset.smul_sum]

lemma DecompP_sum {O Kin Kout K'out : Type} [Fintype O] [DecidableEq O] [Fintype Kin]
    [DecidableEq Kin] [Fintype Kout] [DecidableEq Kout] [Fintype K'out] [DecidableEq K'out]
    (Dout : DecoratedCode F O Kout K'out) (Ob : Set (SupOp F Kin Kout)) (ℓ : ℕ)
    (ρ : Op F (Kin ⊕ Fin ℓ)) {β : Type} (s : Finset β) (g : β → Op F (O ⊕ Fin ℓ))
    (hg : ∀ b ∈ s, DecompP Dout Ob ℓ ρ (g b)) : DecompP Dout Ob ℓ ρ (∑ b ∈ s, g b) :=
  Finset.sum_induction g (DecompP Dout Ob ℓ ρ) (DecompP_add Dout Ob ℓ ρ) (DecompP_zero Dout Ob ℓ ρ) hg

end Main

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {N I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O]
    {Kin K'in Kout K'out : Type} [Fintype Kin] [DecidableEq Kin] [Fintype K'in]
    [DecidableEq K'in] [Fintype Kout] [DecidableEq Kout] [Fintype K'out] [DecidableEq K'out]
    (Q : Circuit F N I O M T) (Erun : Set (Finset (N × Fin T)))
    (Din : DecoratedCode F I Kin K'in) (Dout : DecoratedCode F O Kout K'out)
    (Ob : Set (SupOp F Kin Kout))
    (hQ : Q.IsWellFormed) (hDin : Din.IsValid) (hDout : Dout.IsValid) :
    ((∀ (ℓ : ℕ) (ρ : Op F (Kin ⊕ Fin ℓ)) (σ : Op F (I ⊕ Fin ℓ)),
        IsPauliDev (extBad Din.E (Fin ℓ)) (Din.encSet (Fin ℓ) {ρ}) σ →
        ∀ Fa : Fin T → SupOp F N N, IsPauliFault Fa → IsAvoiding Erun (faultSupp Fa) →
        ∀ ζ : M → ℂ,
          IsDev (extBad Dout.E (Fin ℓ)) (Dout.encSet (Fin ℓ) (logicalImage Ob (Fin ℓ) ρ))
            (Q.corruptedRun Fa ζ (Fin ℓ) σ)) →
      IsFTGadget Q Erun Din Dout Ob) ∧
    (IsFTGadget Q Erun Din Dout Ob →
      (∀ (ℓ : ℕ) (ρ : Op F (Kin ⊕ Fin ℓ)) (σ : Op F (I ⊕ Fin ℓ)),
        IsPauliDev (extBad (∅ : Set (Finset I)) (Fin ℓ)) (Din.encSet (Fin ℓ) {ρ}) σ →
        ∀ Fa : Fin T → SupOp F N N, IsPauliFault Fa → IsAvoiding Erun (faultSupp Fa) →
        ∀ ζ : M → ℂ,
          ∃ (r : ℕ) (σs : Fin r → Op F (O ⊕ Fin ℓ)) (Ls : Fin r → SupOp F Kin Kin),
            Q.corruptedRun Fa ζ (Fin ℓ) σ = ∑ j, σs j ∧
            ∀ j, IsDev (extBad Dout.E (Fin ℓ))
              (Dout.encSet (Fin ℓ) (logicalImage (compRight Ob (Ls j)) (Fin ℓ) ρ)) (σs j)) →
      IsMending Q Erun Din Dout Ob) := by
  constructor
  · intro hyp
    refine ⟨hQ, hDin, hDout, ?_⟩
    intro ℓ ρ σ hσ Fa hFa ζ
    obtain ⟨m, α, P, hP, hFaeq, hav⟩ := hFa
    have hFa' : Fa = fun t => ∑ i, α t i • P t i := funext hFaeq
    subst hFa'
    rw [cr_expand]
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    induction hσ using Submodule.span_induction with
    | mem x hx => exact hyp ℓ ρ x hx _ (fun t => hP t (r t)) (hav r) ζ
    | zero => rw [cr_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [cr_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [cr_smul]; exact Submodule.smul_mem _ c hx
  · intro hG hyp
    refine ⟨hG, ?_⟩
    intro ℓ ρ σ hσ Fa hFa ζ
    obtain ⟨m, α, P, hP, hFaeq, hav⟩ := hFa
    have hFa' : Fa = fun t => ∑ i, α t i • P t i := funext hFaeq
    subst hFa'
    show DecompP Dout Ob ℓ ρ _
    rw [cr_expand]
    refine DecompP_sum Dout Ob ℓ ρ _ _ fun r _ => DecompP_smul Dout Ob ℓ ρ _ _ ?_
    induction hσ using Submodule.span_induction with
    | mem x hx => exact hyp ℓ ρ x hx _ (fun t => hP t (r t)) (hav r) ζ
    | zero => rw [cr_zero]; exact DecompP_zero Dout Ob ℓ ρ
    | add x y _ _ hx hy => rw [cr_add]; exact DecompP_add Dout Ob ℓ ρ _ _ hx hy
    | smul c x _ hx => rw [cr_smul]; exact DecompP_smul Dout Ob ℓ ρ c _ hx
