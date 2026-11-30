-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.minimal_exponent_attained
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:41:22.737557+00:00
-- url     : https://prove2.me/submissions/901e68eb-e293-4d0b-a83b-14da6a9d12cc

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained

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
theorem _root_.solution : MinimalExponentAttained := by
  intro ℓ hℓ H0
  have hne : {n : ℕ | H0 ≤ ℓ ^ n * (ℓ - 1)}.Nonempty := by
    refine ⟨H0, ?_⟩
    have h1 : H0 < ℓ ^ H0 := Nat.lt_pow_self hℓ.one_lt
    have h2 : 1 ≤ ℓ - 1 := by have := hℓ.two_le; omega
    show H0 ≤ ℓ ^ H0 * (ℓ - 1)
    nlinarith
  refine ⟨Nat.sInf_mem hne, fun n hn => ?_⟩
  have := Nat.notMem_of_lt_sInf hn
  simpa using this
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
