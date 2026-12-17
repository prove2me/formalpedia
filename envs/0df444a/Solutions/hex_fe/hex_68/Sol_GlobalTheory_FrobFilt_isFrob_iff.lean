-- Prove2me | solution 1 for GlobalTheory.FrobFilt.isFrob_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:35:52.175356+00:00
-- url     : https://prove2.me/submissions/b78b7d05-38d5-4108-8279-2635efe6ad03

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob
import Theorems.hex_25.hex_0a.Thm_GlobalTheory_MixedLocalChains_FrobQuot_natCast_eq_zero_fibI


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.FrobFilt
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime]
  (B : GlobalTheory.Vert.Model O)
variable {p B}
namespace GlobalTheory.FrobFilt
theorem _root_.solution {F F' : B.X.Modules} : IsFrob p F F' ↔ Nonempty (F' ≅ (frob p B).obj F) :=
  ⟨fun ⟨_, e⟩ => e, fun e => ⟨FrobQuot.natCast_eq_zero_fibI p B, e⟩⟩
end GlobalTheory.FrobFilt
