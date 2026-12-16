-- Prove2me | solution 1 for GlobalTheory.LevDat.half_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:03:22.016526+00:00
-- url     : https://prove2.me/submissions/80097750-2287-46fd-925c-4c70ee318235

import Mathlib
import Definitions.hex_21.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentHalfEqRationalAddNsmulStandardHomStatement
import Definitions.hex_00.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatHalfAdelicHomPairActionLevelsStatement
import Definitions.hex_27.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDatumLawRationalPointsHalfStatement
import Definitions.hex_f2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDatumLawUnderTwoChartLevels
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3e.hex_0e.Thm_GlobalTheory_Mem_ColAd_Near_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
open GlobalTheory GlobalTheory.LevDat
set_option synthInstance.maxHeartbeats 200000
namespace GlobalTheory.LevDat
theorem _root_.solution {D : D7} {m n : ℕ} (e : AE D) (v : Mx D m n) (h : IsHalf e v) (k : ℕ) : IsHalf e (k • v) :=
  fun r c => by
    change e * (k • v r c) = k • v r c
    rw [nsmul_eq_mul, mul_left_comm, h r c, ← nsmul_eq_mul]
end GlobalTheory.LevDat
