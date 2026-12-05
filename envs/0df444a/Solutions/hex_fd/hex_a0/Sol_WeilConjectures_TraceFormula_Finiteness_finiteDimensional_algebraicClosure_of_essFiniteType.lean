-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.finiteDimensional_algebraicClosure_of_essFiniteType
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:52:05.838009+00:00
-- url     : https://prove2.me/submissions/d3528d26-ecf9-487f-9ff0-89d7126e3171

import Mathlib
import Definitions.hex_98.hex_89.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataField

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.finiteDimensional_algebraicClosure_of_essFiniteType`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open scoped IntermediateField.algebraAdjoinAdjoin

namespace WeilConjectures.TraceFormula.Finiteness

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- The algebraic closure of a field in an essentially finite type extension is finite -/
theorem _root_.solution [Algebra.EssFiniteType F E] :
    FiniteDimensional F (algebraicClosure F E) := by
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis F E
  set x : s → E := (↑)
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range x)) E :=
    hs.isAlgebraic_field
  have : Algebra.EssFiniteType (IntermediateField.adjoin F (Set.range x)) E :=
    Algebra.EssFiniteType.of_comp F _ E
  have : FiniteDimensional (IntermediateField.adjoin F (Set.range x)) E :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hle : Module.rank F (algebraicClosure F E) ≤
      Module.finrank (IntermediateField.adjoin F (Set.range x)) E := by
    refine rank_le fun t ht ↦ ?_
    have h1 := linearIndependent_adjoin_of_algebraicIndependent F E hs.1
      (fun i : t ↦ (i : algebraicClosure F E)) ht
    have h2 := (LinearIndependent.iff_fractionRing (Algebra.adjoin F (Set.range x))
      (IntermediateField.adjoin F (Set.range x))).mp h1
    simpa using h2.fintype_card_le_finrank
  exact Module.rank_lt_aleph0_iff.mp (hle.trans_lt Cardinal.natCast_lt_aleph0)

end WeilConjectures.TraceFormula.Finiteness
end

end
