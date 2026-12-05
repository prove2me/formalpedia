-- Prove2me | solution 1 for WeilConjectures.Homological.pullPlus_isLE
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:18:58.825748+00:00
-- url     : https://prove2.me/submissions/c149bcce-8dd9-44d2-bc37-0202570a3833

import Mathlib
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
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
# Solution of `WeilConjectures.Homological.pullPlus_isLE`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso)

namespace WeilConjectures.Homological

section ShortComplexSingle

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end ShortComplexSingle

section DerivedSingle

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]


end DerivedSingle

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


/-- Exact functors preserve boundedness above -/
theorem _root_.solution (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]
    (K : DerivedCategory.Plus A) (e : ℤ) [K.IsLE e] : ((pullPlus φ).obj K).IsLE e := by
  let M := (pullPlus φ).obj K
  apply (M.isLE_ι_obj_iff e).1
  rw [DerivedCategory.isLE_iff]
  intro i hi
  exact (φ.map_isZero (DerivedCategory.Plus.isZero_homology_of_isLE K e i hi)).of_iso
    ((exactPlusHomologyNatIso φ i).app K)

variable {D : Type*} [Category* D]

end Plus

end WeilConjectures.Homological
end

end
