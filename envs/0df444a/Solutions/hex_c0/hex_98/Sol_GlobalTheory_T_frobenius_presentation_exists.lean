-- Prove2me | solution 1 for GlobalTheory.T.frobenius_presentation_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T23:21:41.730814+00:00
-- url     : https://prove2.me/submissions/3c3e5fe9-e8ba-4f39-96f9-cce43836235a

import Mathlib
import Definitions.hex_27.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPresentationExists
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_d3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPresentationExistsStatement
import Theorems.hex_de.hex_58.Thm_GlobalTheory_FrobFilt_exists_pres_isFrob_of_rank_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), ∀ (g : Γ(B.X, ⊤)), IsRootOfP p g p → ∀ R : Pres B, R.r = 1 → Kills g R.mod → ∃ R' : Pres B, IsFrob p R.mod R'.mod := by
  first | exact @GlobalTheory.FrobFilt.exists_pres_isFrob_of_rank_one | exact GlobalTheory.FrobFilt.exists_pres_isFrob_of_rank_one | (intros; apply GlobalTheory.FrobFilt.exists_pres_isFrob_of_rank_one <;> assumption)
end _root_.GlobalTheory.T
