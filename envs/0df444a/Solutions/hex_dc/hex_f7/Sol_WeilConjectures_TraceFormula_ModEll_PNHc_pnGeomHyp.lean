-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.PNHc.pnGeomHyp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:39:05.563382+00:00
-- url     : https://prove2.me/submissions/c59e27e1-6220-499d-b966-eda49415e264

import Mathlib
import Definitions.hex_8f.hex_f6.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy1
import Definitions.hex_2b.hex_47.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy2
import Definitions.hex_44.hex_c7.Def_WeilConjectures_TraceFormula_CorollaryPNHcHyperHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.PNHc.pnGeomHyp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.ModEll.PNCd WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (Ω : Type) [Field Ω] (n : ℕ)

/-- Geometry of the hyperplane complement in projective space -/
theorem _root_.solution : PNGeomHyp := by
  intro Ω _ _ n
  let ι := hyp Ω n
  have hD : openCompl ι = DL Ω n := openCompl_hyp Ω n
  let κ := complι (VL Ω n)
  have hκ : openCompl κ = VL Ω n := by
    ext x
    change x ∉ Set.range κ ↔ _
    rw [range_complι]
    simp
  let c := (PS Ω (n + 1)).isoOfEq hD
  let c' := (SP Ω n).isoOfEq hκ
  let e := c ≪≫ chartIso Ω n ≪≫ c'.symm
  refine ⟨ι, inferInstance, isAffine_openCompl_hyp Ω n, _, κ, inferInstance, e, X'G Ω n,
    pG Ω n, qG Ω n, c.hom ≫ (γG Ω n).toImage, locallyProjective_pG Ω n,
    locallyProjective_qG Ω n, ?_, ?_⟩
  · refine (isPullback_pG Ω n).of_iso' c (Iso.refl _) c (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp [c, Scheme.isoOfEq_hom_ι]
  · refine (isPullback_qG Ω n).of_iso' c (Iso.refl _) c' (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp [e]
    · simp
    · simp [c', Scheme.isoOfEq_hom_ι]

end WeilConjectures.TraceFormula.ModEll.PNHc
end

end
