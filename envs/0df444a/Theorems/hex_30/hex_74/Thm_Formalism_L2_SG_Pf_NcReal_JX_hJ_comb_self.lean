-- Prove2me | Theorems.hex_30.hex_74.Thm_Formalism_L2_SG_Pf_NcReal_JX_hJ_comb_self
-- name    : Formalism.L2.SG.Pf.NcReal.JX.hJ_comb_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:42:45.590507+00:00
-- url     : https://prove2.me/theorems/3074fd97-c175-570d-866f-7c901c06d5f5
-- title:
--   JX: h J comb self
-- statement:
--   The JX construction uses the h J comb self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXSig.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXSig.lean#L38-L46

import Mathlib
import Definitions.hex_6a.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealPf
import Definitions.hex_b4.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalJacobianOfDoubleCoset
import Definitions.hex_b6.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXSig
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

theorem Formalism.L2.SG.Pf.NcReal.JX.hJ_comb_self {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : Fin n → Bool) (x : ι → ℂ) (u : ι → Fin n → ℂ)
    (d : ι → ℝ) (hu : ∀ i j, hJ ε (u i) (u j) = if i = j then (d i : ℂ) else 0) :
    hJ ε (∑ i, x i • u i) (∑ i, x i • u i) = ((∑ i, d i * Complex.normSq (x i) : ℝ) : ℂ) := by sorry
