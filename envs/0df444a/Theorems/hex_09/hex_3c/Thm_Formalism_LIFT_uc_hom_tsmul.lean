-- Prove2me | Theorems.hex_09.hex_3c.Thm_Formalism_LIFT_uc_hom_tsmul
-- name    : Formalism.LIFT.uc_hom_tsmul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:35:45.755974+00:00
-- url     : https://prove2.me/theorems/093c3d79-b217-4c37-9387-60f1008418c2
-- title:
--   LIFT: uc hom tsmul
-- statement:
--   The LIFT construction uses the uc hom tsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LagrangeIdealLifts/CocyclePolynomialDivision/UChase.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LagrangeIdealLifts/CocyclePolynomialDivision/UChase.lean#L128-L129

import Definitions.hex_ef.hex_80.Def_Formalism_LagrangeIdealLifts_Statement
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_8c.hex_f3.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_UChase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.LIFT
variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] {B : Base ℓ A} {M : ℕ}
variable {D D' : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D] [IsScalarTower ℤ_[ℓ] A D]
  [AddCommGroup D'] [Module A D'] [Module ℤ_[ℓ] D'] [IsScalarTower ℤ_[ℓ] A D']
  {W : WD B M D} {W' : WD B M D'}

theorem Formalism.LIFT.uc_hom_tsmul (f : Hom W W') (r : ℤ_[ℓ]) (x : D) : f.f (r • x) = r • f.f x := by sorry
