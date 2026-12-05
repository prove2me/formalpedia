-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isDomain_CL
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:32.564309+00:00
-- url     : https://prove2.me/submissions/a59e0670-20d9-4e87-9daa-9522a28ae719

import Mathlib
import Definitions.hex_c1.hex_5b.Def_WeilConjectures_TraceFormula_FinitenessRadGenSpread

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isDomain_CL`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

section PolyBC

variable (L : Type) [Field L] (C : Type) [CommRing C] [Algebra L C] [Algebra L[X] C]
  [IsScalarTower L L[X] C] (E : Type) [Field E] [Algebra L E]

end PolyBC

section CL

attribute [local instance] Polynomial.algebra

variable (B0 : Type) [CommRing B0] [IsDomain B0] (C0 : Type) [CommRing C0] [IsDomain C0]
  [Algebra B0[X] C0] [Algebra.Etale B0[X] C0]

local notation "LL" => FractionRing B0

/-- The generic fibre of the chart is a domain -/
theorem _root_.solution : IsDomain (CL B0 C0) := by
  let M := (nonZeroDivisors B0).map (Polynomial.C : B0 →+* B0[X])
  have : IsLocalization M LL[X] := Polynomial.isLocalization _ LL
  letI : Algebra C0 ((FractionRing B0)[X] ⊗[B0[X]] C0) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid C0 M) ((FractionRing B0)[X] ⊗[B0[X]] C0) :=
    IsLocalization.tensorRight (S := C0) LL[X] M
  have : IsDomain ((FractionRing B0)[X] ⊗[B0[X]] C0) := by
    refine IsLocalization.isDomain_of_le_nonZeroDivisors
      (S := (FractionRing B0)[X] ⊗[B0[X]] C0) (M := Algebra.algebraMapSubmonoid C0 M) ?_
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h ↦ one_ne_zero (α := C0) ?_
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := C0)
      (mem_nonZeroDivisors_of_ne_zero (Polynomial.C_ne_zero.mpr (nonZeroDivisors.ne_zero hb)))
    apply hreg
    show Polynomial.C b • (1 : C0) = Polynomial.C b • (0 : C0)
    rw [smul_zero, Algebra.smul_def, mul_one]
    exact h
  exact inferInstanceAs (IsDomain ((FractionRing B0)[X] ⊗[B0[X]] C0))

end CL

section GenEquiv

variable (B0 : Type)
  [CommRing B0]
  [IsDomain B0]
  (C0 : Type)
  [CommRing C0]
  [Algebra B0[X] C0]

end GenEquiv

section ChartSmooth

variable {R' K' T : Type} [CommRing R'] [IsDomain R'] [Field K'] [Algebra R' K']
  [IsFractionRing R' K'] [CommRing T] [IsDomain T] [Algebra R'[X] T] [Algebra R' T]
  [IsScalarTower R' R'[X] T] [Algebra.Etale R'[X] T]

end ChartSmooth

end WeilConjectures.TraceFormula.Finiteness
end

end
