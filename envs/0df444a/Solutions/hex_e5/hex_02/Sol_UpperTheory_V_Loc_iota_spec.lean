-- Prove2me | solution 1 for UpperTheory.V.Loc.iota_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:51:04.003495+00:00
-- url     : https://prove2.me/submissions/fbbc5cc4-e9d4-4f34-a37a-80f024563436

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_47.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {Ω : Type} [Field Ω] [CharZero Ω] {v : ℕ} [Fact v.Prime]
variable [IsAlgClosure ℚ Ω]
namespace UpperTheory.V.Loc
theorem _root_.solution (j : Ω →+* Om v) (σ : GQ v) (y : Ω) : j (iota j σ y) = σ (j y) := by
  letI : Algebra Ω (Om v) := j.toAlgebra
  haveI : IsScalarTower ℚ Ω (Om v) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) Ω y
end UpperTheory.V.Loc
