-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.ceilE_le_floor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:05:15.881858+00:00
-- url     : https://prove2.me/submissions/0fdf97c5-54be-46c7-9aab-39ea3e154203

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Theorems.hex_b2.hex_67.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_ceilE_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution (d e : ℕ) : ceilE (d + 2) e ≤ e / (d + 2 - 1) + 1 := by
  have e1 : d + 2 - 1 = d + 1 := rfl
  rw [e1]
  have h := (ceilE_spec d e).2
  have h1 := Nat.div_add_mod e (d + 1)
  have h2 : e % (d + 1) < d + 1 := Nat.mod_lt e (Nat.succ_pos d)
  by_contra hc
  push Not at hc
  have : (e / (d + 1) + 2) * (d + 1) ≤ ceilE (d + 2) e * (d + 1) := Nat.mul_le_mul_right _ hc
  generalize e / (d + 1) = Q at *
  generalize e % (d + 1) = R at *
  nlinarith
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
