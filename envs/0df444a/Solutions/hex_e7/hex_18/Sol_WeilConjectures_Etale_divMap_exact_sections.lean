-- Prove2me | solution 1 for WeilConjectures.Etale.divMap_exact_sections
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:14.498832+00:00
-- url     : https://prove2.me/submissions/9889cda7-6ff5-4b16-8194-a574f579181b

import Mathlib
import Definitions.hex_de.hex_e1.Def_WeilConjectures_Etale_DivisorExact
import Theorems.hex_cf.hex_11.Thm_WeilConjectures_Etale_mem_range_of_locally

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.divMap_exact_sections`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X]

attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg

variable {k : Type} [Field k] [IsSepClosed k] (c : X ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 1 c]

section Nullstellensatz

variable [IsAlgClosed k]

include c in

/-- A section of $j_*\mathbb G_{m,\eta}$ with zero divisor comes from $\mathbb G_m$ -/
theorem _root_.solution (V : X.Etale) (s : ToType ((Gpush X).obj.obj (op V)))
    (hs : (divMap c).hom.app (op V) s = 0) : ∃ t, (incl X).hom.app (op V) t = s := by
  have := chartIncl_isCoverDense c
  refine mem_range_of_locally (incl X) (incl_injective c) _
    ((chartIncl X).is_cover_of_isCoverDense _ V) s fun Y f hf ↦ ?_
  obtain ⟨S⟩ := hf
  have h1 : (divMap c).hom.app (op S.obj.obj) ((Gpush X).obj.map S.map.op s) = 0 := by
    apply Cech.val_injective
    rw [divMap_val, divMapP_naturality, ← divMap_val, hs]
    rfl
  obtain ⟨u, hu⟩ := chart_kernel c S.obj _ h1
  refine ⟨(Gm X).obj.map S.lift.op u, ?_⟩
  rw [NatTrans.naturality_apply (incl X).hom]
  erw [hu]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, S.fac]

end Nullstellensatz

end WeilConjectures.Etale
end

end
