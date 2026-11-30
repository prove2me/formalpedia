-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_cov_of_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:15:25.958775+00:00
-- url     : https://prove2.me/submissions/0821a9c3-fbc9-447b-8236-b884efa92562

import Definitions.hex_f3.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfKnown
import Definitions.hex_38.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfProved
import Theorems.hex_49.hex_98.Thm_Formalism_HermitianLatticeCounting_Final_S7_coverArith
import Theorems.hex_f5.hex_cd.Thm_Formalism_HermitianLatticeCounting_Final_S7_coverRadius
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (P0 b1 Ydat)
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (n f : ℕ) (hf : 1 ≤ f) (rd ρ₀ : ℝ) (hrd : 0 < rd) (hρ₀ : 0 < ρ₀)
    (P : ℝ → Prop) (hP : ∀ R R', R ≤ R' → P R → P R')
    (h : cnd_CovLe (2 * n ^ 2 * f) (Real.sqrt (f : ℝ) / (2 * rd * ρ₀)) P) :
    P (8 * (n : ℝ) ^ 6 * (f : ℝ) ^ ((5 : ℝ) / 2) * rd * ρ₀) := by
  obtain ⟨V, i1, i2, i3, M, hd, hsp, hN, hdual, hR⟩ := h
  have hκ : 0 < Real.sqrt (f : ℝ) / (2 * rd * ρ₀) :=
    div_pos (Real.sqrt_pos.2 (by exact_mod_cast hf)) (by positivity)
  have h1 := Formalism.HermitianLatticeCounting.Final.S7.coverRadius V M hd hsp _ hκ hdual
  have h2 := (Formalism.HermitianLatticeCounting.Final.S7.coverArith n f (Module.finrank ℝ V) rd ρ₀ hf hN hrd hρ₀).2.2
  exact hP _ _ h2 (hR _ h1)
end Formalism.MainNotions.LeviCoordinates
