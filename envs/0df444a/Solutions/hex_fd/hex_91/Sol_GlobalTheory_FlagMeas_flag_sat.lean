-- Prove2me | solution 1 for GlobalTheory.FlagMeas.flag_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:14:36.318736+00:00
-- url     : https://prove2.me/submissions/13751b87-5b24-40ad-a16a-8202241a10b9

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
import Theorems.hex_91.hex_11.Thm_GlobalTheory_FlagMeas_isLat
import Theorems.hex_5c.hex_29.Thm_GlobalTheory_FlagMeas_lam_fg
import Theorems.hex_7a.hex_55.Thm_GlobalTheory_FlagMeas_stepLe_sat
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_83.hex_3b.Thm_Formalism_HN_satBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
theorem _root_.solution (I : AutInst) (x : I.GA) {a : ℕ} {S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)}
    {τ : Fin a → ℝ} (h : HasFlag I x S τ) (i : Fin (a + 1)) : IsSat (rho I x) (lamX I x) (S i) := by
  obtain ⟨h0, -, -, -, hτ, -⟩ := h
  induction i using Fin.cases with
  | zero =>
    rw [h0]
    exact (Formalism.HN.satBasic _ _ _ (rho I x) (lamX I x) (isLat I x _ (lam_fg I x))).2.2.2.2.2.1
  | succ j =>
    rw [(hτ j).2.2.1]
    exact stepLe_sat I x _ (hτ j).1
end GlobalTheory.FlagMeas
