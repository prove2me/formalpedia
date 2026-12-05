-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_isIntegral_CL
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:31.57265+00:00
-- url     : https://prove2.me/submissions/67e577b9-99b0-4a2a-acfe-46856ad08bb9

import Mathlib
import Definitions.hex_c1.hex_5b.Def_WeilConjectures_TraceFormula_FinitenessRadGenSpread

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_isIntegral_CL`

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

variable (g0 : B0[X])
  (hi : ∀ c : C0, ∃ n : ℕ, IsIntegral B0[X] (algebraMap B0[X] C0 g0 ^ n * c))

include hi in
/-- Generic integrality on the generic fibre of the chart -/
theorem _root_.solution (d : CL B0 C0) :
    ∃ n : ℕ, IsIntegral LL[X] (algebraMap LL[X] (CL B0 C0) (gL B0 g0) ^ n * d) := by
  have hG : IsIntegral LL[X] (algebraMap LL[X] (CL B0 C0) (gL B0 g0)) := isIntegral_algebraMap
  have hinr : ∀ c : C0, IsIntegral B0[X] c → IsIntegral LL[X] (clInr B0 C0 c) := fun c hc ↦
    (hc.map (clInr B0 C0)).tower_top
  induction d using TensorProduct.induction_on with
  | zero =>
    refine ⟨0, ?_⟩
    change IsIntegral _ (_ * (0 : CL B0 C0))
    rw [mul_zero]
    exact isIntegral_zero
  | tmul q c =>
    obtain ⟨n, hn⟩ := hi c
    refine ⟨n, ?_⟩
    have h : algebraMap LL[X] (CL B0 C0) (gL B0 g0) ^ n * (by exact q ⊗ₜ c : CL B0 C0) =
        algebraMap LL[X] (CL B0 C0) q * clInr B0 C0 (algebraMap B0[X] C0 g0 ^ n * c) := by
      rw [algebraMap_gL, ← map_pow, clInr_apply, clInr_apply]
      change ((1 : LL[X]) ⊗ₜ[B0[X]] (algebraMap B0[X] C0 g0 ^ n) : LL[X] ⊗[B0[X]] C0) *
          (q ⊗ₜ c : LL[X] ⊗[B0[X]] C0) =
        (q ⊗ₜ (1 : C0) : LL[X] ⊗[B0[X]] C0) *
          ((1 : LL[X]) ⊗ₜ[B0[X]] (algebraMap B0[X] C0 g0 ^ n * c) : LL[X] ⊗[B0[X]] C0)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, one_mul]
    change IsIntegral LL[X] (_ * (by exact q ⊗ₜ c : CL B0 C0))
    rw [h]
    exact isIntegral_algebraMap.mul (hinr _ hn)
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    change IsIntegral LL[X] (_ * ((by exact x : CL B0 C0) + (by exact y : CL B0 C0)))
    rw [pow_add, mul_add]
    have h1 : ∀ z : CL B0 C0, algebraMap LL[X] (CL B0 C0) (gL B0 g0) ^ n *
        algebraMap LL[X] (CL B0 C0) (gL B0 g0) ^ m * z =
        algebraMap LL[X] (CL B0 C0) (gL B0 g0) ^ m *
          (algebraMap LL[X] (CL B0 C0) (gL B0 g0) ^ n * z) := fun z ↦ by ring
    have h2 : ∀ z : CL B0 C0, algebraMap LL[X] (CL B0 C0) (gL B0 g0) ^ n *
        algebraMap LL[X] (CL B0 C0) (gL B0 g0) ^ m * z =
        algebraMap LL[X] (CL B0 C0) (gL B0 g0) ^ n *
          (algebraMap LL[X] (CL B0 C0) (gL B0 g0) ^ m * z) := fun z ↦ by ring
    rw [h1, h2]
    exact ((hG.pow m).mul hn).add ((hG.pow n).mul hm)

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
