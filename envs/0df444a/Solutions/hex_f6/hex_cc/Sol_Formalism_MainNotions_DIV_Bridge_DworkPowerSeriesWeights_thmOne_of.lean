-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.thmOne_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:46:03.807669+00:00
-- url     : https://prove2.me/submissions/f591c229-3275-4d5f-8853-c316ac910110

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_3d.hex_af.Def_Formalism_GaussJetBounds_GaussJetProofs_WeightsAddOverOrbitFamily
import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Theorems.hex_2d.hex_9b.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_yd_colLen_le
import Theorems.hex_8e.hex_43.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_yd_size
import Theorems.hex_5e.hex_9a.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_norm_l_rpow
import Theorems.hex_f4.hex_78.Thm_Formalism_DworkPowerSeriesWeights_oneLetterGauss
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds
namespace Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
theorem _root_.solution (hB : TieB) (hB0 : KernelFromTwistOneLetter) (hF : TieFrameOne) (L : product_zeroth_first_parts.Loc1) (hL : L.AdmB) : L.ThmOne 1 := by
  intro a ha
  obtain ⟨hla, hsz⟩ := ha
  obtain ⟨ep0, hep0, be, h0, h1, h2, h3, h4⟩ := hL
  obtain ⟨K0, ζ, hK0, hζ, hBH⟩ := hB L.l 2 L.J.five_le_l le_rfl even_two be h1 h2 h3 h4
  obtain ⟨g, U, sgn, ep, hep, hg0, hg, hU, hsg, hTh⟩ := hB0 L ep0 be hep0 h3 h0
  have hp : ∀ c : Fin (L.nu.rowLen 0), L.nu.colLen c ≤ L.N0 := fun c => (yd_colLen_le _ _).trans L.nu_rows
  have hl1 : (1 : ℝ) < L.l := by exact_mod_cast (Fact.out : Nat.Prime L.l).one_lt
  have ha1 : (1 : ℝ) ≤ a := hl1.le.trans hla
  have hfl : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast ha1)
  have hsum : (∑ c : Fin (L.nu.rowLen 0), L.nu.colLen c) = L.nu.cells.card := (yd_size _).symm
  have hsa : (∑ c : Fin (L.nu.rowLen 0), L.nu.colLen c) ≤ ⌊a⌋₊ := by
    rw [hsum]
    exact Nat.le_floor hsz
  have hlog : Real.logb L.l (⌊a⌋₊ : ℝ) ≤ Real.logb L.l a :=
    Real.logb_le_logb_of_le hl1 (by exact_mod_cast hfl) (Nat.floor_le (by linarith))
  have h3l : 3 ≤ L.l := (by norm_num : 3 ≤ 5).trans L.J.five_le_l
  refine hF L.l L.N0 L.N1 L.nu hp L.Th ep0 _ hep0 fun I n => ?_
  rw [hTh]
  refine (oneLetterGauss L.l L.N0 L.N1 (L.nu.rowLen 0) h3l K0 hK0 ζ hζ be hBH ep hep g hg0 hg U hU sgn hsg
    (fun c => L.nu.colLen c) hp I ⌊a⌋₊ hfl hsa n).trans ?_
  rw [norm_l_rpow]
  apply Real.rpow_le_rpow_of_exponent_le hl1.le
  rw [hsum]
  change -(product_zeroth_first_parts.rho L.l * _ - _) ≤ -(product_zeroth_first_parts.rho L.l * _ - _)
  have hd : 0 ≤ (L.N0 : ℝ) * L.N1 := by positivity
  have := mul_le_mul_of_nonneg_left hlog hd
  linarith
end Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
