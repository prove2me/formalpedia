-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AffineCurve.subsingleton_Hfin_affine_sepClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:29:57.685076+00:00
-- url     : https://prove2.me/submissions/4ce98f94-0d4a-4124-ace3-57342add3765

import Mathlib
import Definitions.hex_51.hex_93.Def_WeilConjectures_Etale_CurveH1System
import Definitions.hex_ae.hex_8a.Def_WeilConjectures_TraceFormula_FinitenessCdCurveColim
import Definitions.hex_19.hex_41.Def_WeilConjectures_HigherDirectImage_CurveRadIntClosureHeavy
import Theorems.hex_67.hex_1c.Thm_WeilConjectures_PoincareDuality_AffineCurve_subsingleton_Hfin_affine_algClosed
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AffineCurve.subsingleton_Hfin_affine_sepClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.AffineCurve

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

/-- Cohomology of a smooth affine curve over a separably closed field -/
theorem _root_.solution {κ : Type} [Field κ] [IsSepClosed κ] {Y : Scheme.{0}}
    [IsAffine Y] (c : Y ⟶ Spec (.of κ)) [SmoothOfRelativeDimension 1 c] (hℓ : (ℓ : κ) ≠ 0)
    (v : ℕ) (hv : 2 ≤ v) : Subsingleton (Hfin ℓ Y ν v) := by
  let gb := pullback.fst c (HigherDirectImage.Res.specBar κ)
  let cb := pullback.snd c (HigherDirectImage.Res.specBar κ)
  have : SmoothOfRelativeDimension 1 cb :=
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
    MorphismProperty.pullback_snd _ _ inferInstance
  haveI : IsAffine (pullback c (HigherDirectImage.Res.specBar κ)) := isAffine_of_isAffineHom cb
  have hℓ' : (ℓ : AlgebraicClosure κ) ≠ 0 := by
    rw [← map_natCast (algebraMap κ (AlgebraicClosure κ))]
    exact (map_ne_zero _).mpr hℓ
  have h1 : Subsingleton (Hfin ℓ (pullback c (HigherDirectImage.Res.specBar κ)) ν v) :=
    subsingleton_Hfin_affine_algClosed ℓ ν cb hℓ' v hv
  let F := const Y (Lam ℓ ν)
  have h2 : Subsingleton (((smallEtalePullback gb).obj F).H v) :=
    @Equiv.subsingleton _ _ (hIso (constIso gb (Lam ℓ ν)) v).toEquiv h1
  have h3 := TraceFormula.Finiteness.subsingleton_ext_top_of_H ((smallEtalePullback gb).obj F) v
  have h4 : Subsingleton (Abelian.Ext (freeSheaf (Scheme.smallEtaleTopology Y) (topEtale Y)) F v) :=
    ⟨fun a b ↦ (HigherDirectImage.Res.bijective_res_algebraicClosure c F v).1 (h3.elim _ _)⟩
  exact subsingleton_H_of_ext (Scheme.smallEtaleTopology Y) (termIsTerminal Y) F v h4

end WeilConjectures.PoincareDuality.AffineCurve
end

end
