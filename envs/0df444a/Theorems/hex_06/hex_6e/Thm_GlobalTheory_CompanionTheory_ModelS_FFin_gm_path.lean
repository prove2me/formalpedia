-- Prove2me | Theorems.hex_06.hex_6e.Thm_GlobalTheory_CompanionTheory_ModelS_FFin_gm_path
-- name    : GlobalTheory.CompanionTheory.ModelS.FFin.gm_path
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:23:19.591011+00:00
-- url     : https://prove2.me/theorems/066efacc-674d-5333-ad78-6606feb46c54
-- title:
--   FFin: gm path
-- statement:
--   The FFin construction uses the gm path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddSingle.lean#L238-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddSingle.lean#L238-L263

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_bd.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_DetPowSmooth
import Definitions.hex_4f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleKStable
import Definitions.hex_29.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddSingle
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.FFin
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.FFin.gm_path (j : Fin n) (X : Mat n) (hX : Xᴴ = -X) (g : Mat n) (t : ℝ) :
    GlobalTheory.CompanionTheory.ModelS.gm j (g + t • (g * X)) =
      ((g.submatrix (GlobalTheory.CompanionTheory.ModelS.ini j) id) * (g.submatrix (GlobalTheory.CompanionTheory.ModelS.ini j) id)ᴴ -
        ((t ^ 2 : ℝ) : ℂ) • ((g.submatrix (GlobalTheory.CompanionTheory.ModelS.ini j) id) * (X * X) *
          (g.submatrix (GlobalTheory.CompanionTheory.ModelS.ini j) id)ᴴ)).det := by sorry
