-- Prove2me | solution 1 for WeilConjectures.Etale.stage_algPt_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:03.010311+00:00
-- url     : https://prove2.me/submissions/2930a980-20a1-43bf-8964-98b01e55974b

import Mathlib
import Theorems.hex_49.hex_4e.Thm_WeilConjectures_Etale_algPt_comp_spec_preimage_algebraic
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.stage_algPt_polynomial`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- The canonical geometric point of an affine scheme satisfies the algebraicity hypothesis -/
theorem _root_.solution {A : Type} [CommRing A] (p : Spec (.of A)) :
    ∀ z : AlgebraicClosure ((Spec (.of A)).residueField p), ∃ q : Polynomial A,
      q.map (Spec.preimage (algPt (Spec (.of A)) p)).hom ≠ 0 ∧
      (q.map (Spec.preimage (algPt (Spec (.of A)) p)).hom).eval z = 0 := by
  let k := p.asIdeal.ResidueField
  let σ : A →+* k := algebraMap A k
  have hκ (z : k) : ∃ q : Polynomial A, q.map σ ≠ 0 ∧ (q.map σ).eval z = 0 := by
    obtain ⟨a', b', hb', rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ p.asIdeal) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
    have hmap (x : A) :
        algebraMap (A ⧸ p.asIdeal) k (Ideal.Quotient.mk _ x) = σ x :=
      (IsScalarTower.algebraMap_apply A (A ⧸ p.asIdeal) k x).symm
    have hb : σ b ≠ 0 := by
      rw [← hmap]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb'
    rw [hmap, hmap]
    refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
    · intro hz
      have h := congrArg (fun q : Polynomial k => q.coeff 1) hz
      apply hb
      simpa [Polynomial.coeff_sub, Polynomial.coeff_C_mul] using h
    · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_comm, div_mul_cancel₀ _ hb, sub_self]
  have h := algPt_comp_spec_preimage_algebraic (RingHom.id A) p (by
    simpa only [RingHom.comp_id] using hκ)
  simpa only [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id] using h

end WeilConjectures.Etale
end

end
