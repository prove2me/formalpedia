-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModelS.FDer.Rd_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:31:20.926503+00:00
-- url     : https://prove2.me/submissions/67f412d1-da72-4d78-9be4-7489c414f121

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_ab.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionDerivativeAtOne
import Theorems.hex_a9.hex_c6.Thm_GlobalTheory_CompanionTheory_ModelS_FDer_fRaw_off
import Theorems.hex_c4.hex_b7.Thm_GlobalTheory_CompanionTheory_ModelS_FDer_Rd_one
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS
open GlobalTheory.CompanionTheory.ModelS.FDer
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ModelS.FDer
theorem _root_.solution {lam : Fin n → ℤ} {lev : Fin n → ℕ} (hl : IsLev lam lev) (F : SmF n) (hF : F.1 = fRaw lam lev)
    {a b : Fin n} (hab : a ≠ b) (hle : lev b ≤ lev a) (c : ℂ) : Rd (single a b c) F.1 1 = 0 := by
  apply Rd_one
  have : (fun t : ℝ => F.1 (1 + t • (single a b c : Mat n))) = fun _ => 1 := by
    funext t
    rw [hF, Matrix.smul_single, fRaw_off hl hab hle]
  rw [this]
  exact hasDerivAt_const _ _
end GlobalTheory.CompanionTheory.ModelS.FDer
