-- Prove2me | solution 1 for GlobalTheory.T.mean_ge_transfer_dictionary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:27.039501+00:00
-- url     : https://prove2.me/submissions/a6d5ab7e-fa51-4c0a-a814-016f88ec29c8

import Mathlib
import Definitions.hex_27.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanGeTransferDictionary
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cd.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanGeTransferDictionaryStatement
import Theorems.hex_b1.hex_7a.Thm_Formalism_MainNotions_GL3Theta_IsModel_toU
import Theorems.hex_a8.hex_e2.Thm_GlobalTheory_SlopeDesc_meanGe_descent
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (T : Core D) (j : ℕ) (Y : Deep T j) (e : ℕ) (o : ℝ), Y.Good e o → 2 < Module.finrank ℚ D.host.E / 2 → ∀ (c' : Coeff Y.d.l₂), Y.d.c₂.F ≤ c'.F → ∀ (U' : GlobalTheory.ShFam.UnfFam Y.d.Xo₂ c' D.R.r (-D.host.xi0)) (u : GlobalTheory.AllWt.Weight (T.Q.Dw j)) (B X : ℝ), (∀ τ, StrictAnti (u τ)) → MeanGe (fun σ => GlobalTheory.ThetaDictCompare.toU (U'.U σ)) (xiR D) u B X → MeanGe Y.U (xiR D) u B X := by
  first | exact @GlobalTheory.SlopeDesc.meanGe_descent | exact GlobalTheory.SlopeDesc.meanGe_descent | (intros; apply GlobalTheory.SlopeDesc.meanGe_descent <;> assumption)
end _root_.GlobalTheory.T
