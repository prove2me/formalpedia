-- Prove2me | solution 1 for WeilConjectures.Etale.excision_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:02.280304+00:00
-- url     : https://prove2.me/submissions/8f06dd75-5162-4560-a458-956344fa951c

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Theorems.hex_a7.hex_3e.Thm_WeilConjectures_Etale_shortExact_of_fibers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.excision_shortExact`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- The excision sequence for a closed immersion is short exact -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf X) : (excisionComplex i F).ShortExact := by
  apply shortExact_of_fibers (isConservative_openClosed (jCompl i) i (openCompl_cover i))
  rintro ⟨_, ⟨t⟩⟩
  cases t with
  | inl t =>
    refine ShortComplex.shortExact_of_iso
      ((excisionComplex i F).mapNatIso (sheafFiberOpenIso (jCompl i) i t)).symm ?_
    have h₁ : ((excisionComplex i F).map (restr (jCompl i))).ShortExact := by
      have : IsIso ((excisionComplex i F).map (restr (jCompl i))).f := isIso_restr_counit i F
      have hz : IsZero ((excisionComplex i F).map (restr (jCompl i))).X₃ :=
        isZero_restr_pushforward (jCompl i) i _
      have : Epi ((excisionComplex i F).map (restr (jCompl i))).g := hz.epi _
      refine ⟨?_⟩
      rw [ShortComplex.exact_iff_epi _ (hz.eq_of_tgt _ _)]
      infer_instance
    exact h₁.map_of_exact (sf (Scheme.pointSmallEtale (geomPt _ t)))
  | inr t =>
    have : (smallEtalePullback i).IsLeftAdjoint :=
      (smallEtalePullbackPushforwardAdjunction i).isLeftAdjoint
    refine ShortComplex.shortExact_of_iso
      ((excisionComplex i F).mapNatIso (sheafFiberClosedIso (jCompl i) i t)).symm ?_
    have h₁ : ((excisionComplex i F).map (smallEtalePullback i)).ShortExact := by
      have : IsIso ((excisionComplex i F).map (smallEtalePullback i)).g := isIso_pullback_unit i F
      have hz : IsZero ((excisionComplex i F).map (smallEtalePullback i)).X₁ :=
        isZero_pullback_shriek (jCompl i) i _
      have : Mono ((excisionComplex i F).map (smallEtalePullback i)).f := hz.mono _
      refine ⟨?_⟩
      rw [ShortComplex.exact_iff_mono _ (hz.eq_of_src _ _)]
      infer_instance
    exact h₁.map_of_exact (sf (Scheme.pointSmallEtale (geomPt Z t)))

end WeilConjectures.Etale
end

end
