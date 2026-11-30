-- Prove2me | Theorems.hex_43.hex_7c.Thm_GlobalTheory_QuotCoord_mul_fcoord
-- name    : GlobalTheory.QuotCoord.mul_fcoord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:41:43.708786+00:00
-- url     : https://prove2.me/theorems/437ce627-fc34-42da-a9c1-f87093b19361
-- title:
--   Quot Coord: mul fcoord
-- statement:
--   The Quot Coord construction uses the mul fcoord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/QuotientLatticeRealizedIsometrically.lean#L100-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/QuotientLatticeRealizedIsometrically.lean#L100-L106

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_bc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_QuotientLatticeRealizedIsometrically
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HN Formalism.HermitianLatticesTheory Matrix NumberField Finset
open GlobalTheory GlobalTheory.QuotCoord
open QuotientRealization
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] {n m : ℕ}
omit [StarRing K] [IsTotallyComplex K]

theorem GlobalTheory.QuotCoord.mul_fcoord (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (w : InfinitePlace K)
    (hX : IsUnit (X w).det) (q : Matrix (Fin m) (Fin n) K) (y : Fin n → K) :
    (q.map w.embedding * X w) *ᵥ fcoord (Pi.basisFun K (Fin n)) X w y =
      vecAt (Pi.basisFun K (Fin m)) w (q *ᵥ y) := by sorry
