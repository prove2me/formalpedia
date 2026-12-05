-- Prove2me | solution 1 for WeilConjectures.TraceFormula.MatCx.Hendo_pow
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-26T05:38:18.193109+00:00
-- url     : https://prove2.me/submissions/64a16926-d90b-41cd-9a3a-a0ee2bb705d1

import Mathlib
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.MatCx.Hendo_pow`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.TraceFormula

open Matrix

universe u v

namespace MatCx

variable {R : Type u} [CommRing R] {r : ℕ → ℕ} (C : MatCx R r)

variable {C}

/-- Cohomology of a matrix complex commutes with powers of an endomorphism: $H^i(\varphi^m)=H^i(\varphi)^m$ -/
theorem _root_.solution {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ) (i m : ℕ) :
    Hendo (hφ.pow m) i = Hendo hφ i ^ m := by
  induction m with
  | zero =>
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, pow_zero, Module.End.one_apply]
    change C.cls (cycEndo (hφ.pow 0) i z) = C.cls z
    congr 1
    exact Subtype.ext (by simp [cycEndo])
  | succ m ih =>
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, pow_succ, Module.End.mul_apply]
    rw [← ih]
    change C.cls (cycEndo (hφ.pow (m + 1)) i z) = C.cls (cycEndo (hφ.pow m) i (cycEndo hφ i z))
    congr 1
    exact Subtype.ext (by simp [cycEndo, pow_succ, Matrix.mulVec_mulVec])

variable {S : Type v} [CommRing S] (f : R →+* S)

variable {f} {C' : MatCx S r}

end MatCx

end WeilConjectures.TraceFormula
end

end
