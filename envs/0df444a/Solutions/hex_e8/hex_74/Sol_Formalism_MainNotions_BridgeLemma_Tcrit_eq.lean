-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.Tcrit_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:53:23.27127+00:00
-- url     : https://prove2.me/submissions/1d798afc-8cd6-4365-bbde-cdd750c780b0

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Theorems.hex_a6.hex_10.Thm_Formalism_MainNotions_BridgeLemma_cast_tri

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) (hka : 0 ≤ D.host.ka) :
    Sz.Tcrit D.R.k D.R.m D.host.ka D.host.rdE (gg D) (VV D τ) (vand (uS D u τ)) = Tcrit D u τ := by
  have hm : 1 ≤ D.R.m := by
    have := D.R.two_le_m
    omega
  have e1 : (((D.R.m - 1) * D.R.k + D.R.m * (D.R.m - 1) / 2 : ℕ) : ℝ) =
      ((D.R.m : ℝ) - 1) * D.R.k + (D.R.m : ℝ) * ((D.R.m : ℝ) - 1) / 2 := by
    rw [Nat.cast_add, cast_tri _ hm, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
  have e2 : ((D.R.k * D.R.m + D.R.m * (D.R.m - 1) / 2 : ℕ) : ℝ) =
      (D.R.k : ℝ) * D.R.m + (D.R.m : ℝ) * ((D.R.m : ℝ) - 1) / 2 := by
    rw [Nat.cast_add, cast_tri _ hm, Nat.cast_mul]
  unfold Formalism.FourierDecayAlt.Sz.Tcrit Formalism.FourierDecayAlt.Sz.TcritPow Formalism.MainNotions.S.Tcrit
  rw [← Real.rpow_natCast D.host.ka, e1, ← Real.rpow_natCast (gg D), e2, ← Real.rpow_neg hka]
end Formalism.MainNotions.BridgeLemma
