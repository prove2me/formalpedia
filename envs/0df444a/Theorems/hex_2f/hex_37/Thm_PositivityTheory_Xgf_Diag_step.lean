-- Prove2me | Theorems.hex_2f.hex_37.Thm_PositivityTheory_Xgf_Diag_step
-- name    : PositivityTheory.Xgf.Diag.step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:35:45.574678+00:00
-- url     : https://prove2.me/theorems/2f37362d-1f1a-57ce-9ae0-7ffb87a5bff6
-- title:
--   Diag: step
-- statement:
--   The Diag construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsUnitValueSkewHermitian.lean#L301-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsUnitValueSkewHermitian.lean#L301-L357

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.Diag
open PositivityTheory.Xgf.Aniso
variable {R : Type} [CommRing R] [StarRing R]

theorem PositivityTheory.Xgf.Diag.step {n : ℕ} (G : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hG : Gᴴ = -G) (x : Fin (n + 1) → R)
    (hx0 : IsUnit (x 0)) (hu : IsUnit (hf G x x)) :
    ∃ T : Matrix (Fin (n + 1)) (Fin (n + 1)) R, IsUnit T.det ∧ (∀ j : Fin n, (T * G * Tᴴ) j.succ 0 = 0) ∧
      ∀ j : Fin n, (T * G * Tᴴ) 0 j.succ = 0 := by sorry
