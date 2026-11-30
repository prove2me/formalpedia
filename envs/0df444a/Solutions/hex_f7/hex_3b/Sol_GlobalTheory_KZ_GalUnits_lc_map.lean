-- Prove2me | solution 1 for GlobalTheory.KZ.GalUnits.lc_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:00:31.604817+00:00
-- url     : https://prove2.me/submissions/de9cd28b-af69-498c-9ab9-2d1d6da4a8af

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_51.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitCoeffGaloisLevelStatement
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.KZ GlobalTheory.Sieg GlobalTheory.QFam Cardinal
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GalUnits
namespace GlobalTheory.KZ.GalUnits
theorem _root_.solution {R S : Type} [Zero R] [Zero S] (M : ℕ) (k : ℤ) (A : ℕ → R) (g : R → S) (hg : g 0 = 0) (r : ℚ) :
    lc M k (fun n => g (A n)) r = g (lc M k A r) := by
  unfold lc
  split_ifs <;> simp [hg]
end GlobalTheory.KZ.GalUnits
