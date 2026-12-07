-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpConst.piHat_pow_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:29.763606+00:00
-- url     : https://prove2.me/submissions/6cbd954a-b124-42a8-a1aa-38787ccaac8d

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_16.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionConstantsGaloisComm
import Theorems.hex_0b.hex_d2.Thm_GlobalTheory_BKGal_JumpConst_root_pow_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpConst
variable {l : ℕ} [hl : Fact l.Prime]
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O]
variable {O}
variable {O : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {e : ℕ} [NeZero e] (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  [NormedAlgebra ℚ_[l] K] [CompleteSpace K] (ϖ : PiSys l e)
variable (O)
namespace GlobalTheory.BKGal.JumpConst
theorem _root_.solution : piHat O K ^ e + (l : Ahat O K l e) = 0 := by
  rw [piHat, ← map_pow, ← map_natCast (AhatEq.equivAhat O K l e) l, ← map_add,
    ← map_natCast (PowerSeries.C (R := AdjoinRoot (Polynomial.X ^ e + Polynomial.C (l : K)))) l, ← map_pow, ← map_add,
    root_pow_add, map_zero, map_zero]
end GlobalTheory.BKGal.JumpConst
