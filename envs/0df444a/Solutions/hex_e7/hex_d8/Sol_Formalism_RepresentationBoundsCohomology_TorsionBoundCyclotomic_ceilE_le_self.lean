-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.ceilE_le_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:05:20.977468+00:00
-- url     : https://prove2.me/submissions/c3f4fb41-f8dd-47a4-8470-b612e4b10b7c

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
theorem _root_.solution (d e : ℕ) : ceilE (d + 2) e ≤ e := by
  have h := (ceilE_spec d e).2
  by_contra hc
  push Not at hc
  have : (e + 1) * (d + 1) ≤ ceilE (d + 2) e * (d + 1) := Nat.mul_le_mul_right _ hc
  nlinarith
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
