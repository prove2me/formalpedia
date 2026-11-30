-- Prove2me | Theorems.hex_36.hex_7b.Thm_UpperTheory_V_U3_GLift_hasMult
-- name    : UpperTheory.V.U3.GLift.hasMult
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:38.259909+00:00
-- url     : https://prove2.me/theorems/367b4980-5b1a-4dae-ae5a-f6453e00f7a6
-- title:
--   GLift: has Mult
-- statement:
--   The GLift construction uses the has Mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/GRepresents.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/GRepresents.lean#L48-L48

import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_4c.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GRepresents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.U3
open Matrix IsLocalRing UpperTheory.V.Alg
variable (O : Type) [CommRing O] [IsLocalRing O] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
variable (η : Γ →* ℤˣ) (Ψ : Γ →* Oˣ)
variable {O η Ψ} {R R' : Type} [CommRing R] [Algebra O R] [IsCO O R] [CommRing R'] [Algebra O R'] [IsCO O R']

theorem UpperTheory.V.U3.GLift.hasMult (r : GLift O η Ψ R) : HasMult η r.hom := by sorry
