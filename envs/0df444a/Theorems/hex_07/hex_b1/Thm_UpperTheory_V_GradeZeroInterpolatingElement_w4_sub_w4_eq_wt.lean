-- Prove2me | Theorems.hex_07.hex_b1.Thm_UpperTheory_V_GradeZeroInterpolatingElement_w4_sub_w4_eq_wt
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.w4_sub_w4_eq_wt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:17:09.550401+00:00
-- url     : https://prove2.me/theorems/07b1743b-06b4-55dd-a43c-5a8295c9f516
-- title:
--   Grade Zero Interpolating Element: w4 sub w4 eq wt
-- statement:
--   The Grade Zero Interpolating Element construction uses the w4 sub w4 eq wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ResidueCharMemLevelPrimes.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ResidueCharMemLevelPrimes.lean#L15-L15

import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocDefs
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_d2.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ResidueCharMemLevelPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV
open UpperTheory UpperTheory.V UpperTheory.V.GradeZeroInterpolatingElement
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}

theorem UpperTheory.V.GradeZeroInterpolatingElement.w4_sub_w4_eq_wt (i j : Fin 4) : w4 i - w4 j = wt i j := by sorry
