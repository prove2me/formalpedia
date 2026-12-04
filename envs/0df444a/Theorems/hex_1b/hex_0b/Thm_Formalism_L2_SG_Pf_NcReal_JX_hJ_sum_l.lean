-- Prove2me | Theorems.hex_1b.hex_0b.Thm_Formalism_L2_SG_Pf_NcReal_JX_hJ_sum_l
-- name    : Formalism.L2.SG.Pf.NcReal.JX.hJ_sum_l
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:18.095031+00:00
-- url     : https://prove2.me/theorems/1b0b7663-49e6-59af-a1ed-2f0d416a2e82
-- title:
--   JX: h J sum l
-- statement:
--   The JX construction uses the h J sum l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXSig.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXSig.lean#L30-L32

import Mathlib
import Definitions.hex_6a.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealPf
import Definitions.hex_b4.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalJacobianOfDoubleCoset
import Definitions.hex_b6.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXSig
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.WFL Formalism.QuantumDeterminants Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {n : ℕ}

theorem Formalism.L2.SG.Pf.NcReal.JX.hJ_sum_l {ι : Type*} [Fintype ι] (ε : Fin n → Bool) (x : ι → ℂ) (u : ι → Fin n → ℂ) (w : Fin n → ℂ) :
    hJ ε (∑ i, x i • u i) w = ∑ i, conj (x i) * hJ ε (u i) w := by sorry
