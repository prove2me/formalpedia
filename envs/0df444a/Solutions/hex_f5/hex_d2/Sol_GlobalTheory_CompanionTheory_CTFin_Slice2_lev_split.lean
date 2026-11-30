-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.Slice2.lev_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:23:02.910407+00:00
-- url     : https://prove2.me/submissions/d8eae37d-c252-4c09-b047-5a89274eea26

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice2
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace GlobalTheory.CompanionTheory.CTFin.Slice2
theorem _root_.solution (R : Type) [CommRing R] (a : GL (Fin r) R) (b : GL (Fin s) R) :
    lev R r s (a, b) = lev R r s (1, b) * lev R r s (a, 1) := by
  rw [← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
end GlobalTheory.CompanionTheory.CTFin.Slice2
