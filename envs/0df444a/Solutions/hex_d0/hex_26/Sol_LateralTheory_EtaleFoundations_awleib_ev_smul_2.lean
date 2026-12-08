-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.awleib_ev_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:16:41.183264+00:00
-- url     : https://prove2.me/submissions/35ae6a5c-f78e-40eb-bad4-6e921a1c5c83

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_98.hex_63.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupCochainExistsForPairing
import Definitions.hex_6c.hex_06.Def_Development_EtaleCohomology_TateTwists_EtaleCochainDifferentialEvaluationDegreeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
theorem solution {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (u : ℤˣ)
    (α : Cochain ((chains R).obj E) I n)
    (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev (u • α) p s h U x = u • ev α p s h U x := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
