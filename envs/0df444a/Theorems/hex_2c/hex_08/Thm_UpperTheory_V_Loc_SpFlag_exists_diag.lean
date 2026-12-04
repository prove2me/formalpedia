-- Prove2me | Theorems.hex_2c.hex_08.Thm_UpperTheory_V_Loc_SpFlag_exists_diag
-- name    : UpperTheory.V.Loc.SpFlag.exists_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:44:25.400271+00:00
-- url     : https://prove2.me/theorems/2c087caf-10c1-5fd7-9237-15bd143e555a
-- title:
--   Sp Flag: exists diag
-- statement:
--   The Sp Flag construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L117-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L117-L170

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_01.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpFlag
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.SpFlag
open Polynomial
variable {R E : Type} [CommRing R] [CommRing E]

theorem UpperTheory.V.Loc.SpFlag.exists_diag (π : R →+* E) (hπ : ∀ a, π a = 1 → IsUnit a) {X : M4 R} {c : Fin 4 → R}
    (hd : ∀ i j, i ≠ j → IsUnit (c i - c j)) (hc : X.charpoly = ∏ j, (Polynomial.X - C (c j)))
    (H : X.map π = Matrix.diagonal fun a => π (c a)) :
    ∃ k : (M4 R)ˣ, X * k = k * Matrix.diagonal c ∧ (k : M4 R).map π = 1 ∧
      (X.BlockTriangular id → (k : M4 R).BlockTriangular id) := by sorry
