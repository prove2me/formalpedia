-- Prove2me | Theorems.hex_38.hex_d7.Thm_GroundTheory_Global_residue_natCast_ne_zero
-- name    : GroundTheory.Global.residue_natCast_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:00:10.587733+00:00
-- url     : https://prove2.me/theorems/38d79d50-ff43-5972-a8cc-593967aa5d4d
-- title:
--   Global: residue nat Cast ne zero
-- statement:
--   The Global construction uses the residue nat Cast ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L175-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L175-L178

import Mathlib
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
import Definitions.hex_a4.hex_66.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SingularCubic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
open IsDedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {F : Type*} [Field F] [Algebra R F]
  [IsFractionRing R F] (v : HeightOneSpectrum R)

theorem GroundTheory.Global.residue_natCast_ne_zero {n : ℕ} (hn : (n : R) ∉ v.asIdeal) :
    (n : ResidueField (v.valuationSubringAtPrime F)) ≠ 0 := by sorry
