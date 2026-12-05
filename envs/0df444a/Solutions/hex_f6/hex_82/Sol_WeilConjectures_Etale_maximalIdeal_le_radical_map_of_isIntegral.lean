-- Prove2me | solution 1 for WeilConjectures.Etale.maximalIdeal_le_radical_map_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:13.027965+00:00
-- url     : https://prove2.me/submissions/6958f5cb-5a2c-4a12-b483-70ffab6b13e5

import Mathlib
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.maximalIdeal_le_radical_map_of_isIntegral`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.Etale

/-- $\mathfrak m_S\subseteq\sqrt{\mathfrak m_{A_1}S}$ for $S$ integral local -/
theorem _root_.solution (A₁ S : Type) [CommRing A₁] [IsLocalRing A₁]
    [CommRing S] [IsLocalRing S] [Algebra A₁ S] [Algebra.IsIntegral A₁ S] :
    maximalIdeal S ≤ ((maximalIdeal A₁).map (algebraMap A₁ S)).radical := by
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P ⟨hIP, hP⟩ ↦ ?_
  have hc : P.comap (algebraMap A₁ S) = maximalIdeal A₁ :=
    ((maximalIdeal.isMaximal A₁).eq_of_le (hP.comap (algebraMap A₁ S)).ne_top
      (Ideal.map_le_iff_le_comap.1 hIP)).symm
  have hPmax : P.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P (hc ▸ maximalIdeal.isMaximal A₁)
  exact (IsLocalRing.eq_maximalIdeal hPmax).ge

end WeilConjectures.Etale
end

end
