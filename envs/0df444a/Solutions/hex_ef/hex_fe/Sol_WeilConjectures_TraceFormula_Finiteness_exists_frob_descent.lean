-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_frob_descent
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:59:49.115968+00:00
-- url     : https://prove2.me/submissions/bc55c459-3fbb-49cb-98d6-0529022b0e4f

import Mathlib
import Theorems.hex_03.hex_45.Thm_WeilConjectures_TraceFormula_Finiteness_exists_finset_descent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_frob_descent`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

variable (L : Type) [Field L] (C : Type) [CommRing C] [Algebra L C] [Algebra L[X] C]
  [IsScalarTower L L[X] C]

section Perfect

variable [IsDomain C] [Algebra.Smooth L C] (Lp : Type) [Field Lp] [Algebra L Lp]
  [IsPurelyInseparable L Lp]

end Perfect

section PerfectN

variable [IsDomain C] [Algebra.Smooth L C] (g : L[X]) (hgu : IsUnit (algebraMap L[X] C g))
  (hgi : ∀ c : C, ∃ n : ℕ, IsIntegral L[X] (algebraMap L[X] C g ^ n * c))
  (Lp : Type) [Field Lp] [Algebra L Lp] [IsPurelyInseparable L Lp] [PerfectField Lp]

end PerfectN

section Compare

variable (Lp : Type) [Field Lp] [Algebra L Lp] (E : Type) [Field E] [Algebra L E] [Algebra E Lp]
  [IsScalarTower L E Lp]

end Compare

section Main

variable (Lp : Type) [Field Lp] [Algebra L Lp] (E : Type) [Field E] [Algebra L E] [Algebra E Lp]
  [IsScalarTower L E Lp]

end Main

/-- Smoothness and étale boundary after a high Frobenius twist -/
theorem _root_.solution [IsDomain C] [Algebra.Smooth L C] (g : L[X])
    (hgu : IsUnit (algebraMap L[X] C g))
    (hgi : ∀ c : C, ∃ n : ℕ, IsIntegral L[X] (algebraMap L[X] C g ^ n * c)) :
    ∃ e0 : ℕ, ∀ e ≥ e0, letI := frobAlgebra L e
      Algebra.Smooth (FrobTw L e) (integralClosure (FrobTw L e)[X] (BC L C (FrobTw L e))) ∧
      Algebra.Etale (FrobTw L e) (integralClosure (FrobTw L e)[X] (BC L C (FrobTw L e)) ⧸
        (Ideal.span {algebraMap (FrobTw L e)[X] (integralClosure (FrobTw L e)[X]
          (BC L C (FrobTw L e))) (gE L (FrobTw L e) g)}).radical) := by
  classical
  let Lp := perfectClosure L (AlgebraicClosure L)
  obtain ⟨S, hS⟩ := exists_finset_descent L C g hgu hgi Lp
  set q := ringExpChar L
  have : ExpChar L q := ringExpChar.expChar L
  have : ExpChar Lp q := expChar_of_injective_algebraMap (algebraMap L Lp).injective q
  have : PerfectRing Lp q := PerfectField.toPerfectRing q
  have hs : ∀ s : Lp, ∃ n : ℕ, ∃ l : L, algebraMap L Lp l = s ^ q ^ n := fun s ↦ by
    obtain ⟨n, l, hl⟩ := (isPurelyInseparable_iff_pow_mem L q).mp inferInstance s
    exact ⟨n, l, hl⟩
  choose n l hl using hs
  refine ⟨S.sup n, fun e he ↦ ?_⟩
  letI := frobAlgebra L e
  letI : Algebra (FrobTw L e) Lp :=
    (((iterateFrobeniusEquiv Lp q e).symm : Lp →+* Lp).comp (algebraMap L Lp)).toAlgebra
  have hinv : ∀ x : Lp, (iterateFrobeniusEquiv Lp q e).symm (x ^ q ^ e) = x := fun x ↦ by
    rw [RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_def]
  have : IsScalarTower L (FrobTw L e) Lp := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap L Lp x =
      (iterateFrobeniusEquiv Lp q e).symm (algebraMap L Lp (iterateFrobenius L q e x))
    rw [iterateFrobenius_def, map_pow, hinv]
  refine hS (FrobTw L e) fun s hsS ↦ ?_
  have hle : n s ≤ e := (Finset.le_sup hsS).trans he
  refine ⟨(l s ^ q ^ (e - n s) : L), ?_⟩
  change (iterateFrobeniusEquiv Lp q e).symm (algebraMap L Lp (l s ^ q ^ (e - n s))) = s
  rw [map_pow, hl, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hle, hinv]

end WeilConjectures.TraceFormula.Finiteness
end

end
