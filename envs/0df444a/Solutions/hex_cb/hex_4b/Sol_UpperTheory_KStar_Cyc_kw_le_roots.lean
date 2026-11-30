-- Prove2me | solution 1 for UpperTheory.KStar.Cyc.kw_le_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:42:08.570074+00:00
-- url     : https://prove2.me/submissions/b496b397-059c-447e-ba15-b806248a57fb

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_ec.hex_f4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FiniteDimensionalRoots
import Theorems.hex_f0.hex_e3.Thm_UpperTheory_KStar_Cyc_le_roots_of_dense
import Theorems.hex_76.hex_d1.Thm_UpperTheory_KStar_Cyc_lcm_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open UpperTheory UpperTheory.KStar UpperTheory.KStar.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.KStar.Cyc
theorem _root_.solution {φ : Formalism.HC.Frame} (H : Formalism.HC.HostRaw φ) {Ω : Type} [Field Ω] [Algebra H.E Ω]
    {Gw : Subgroup (Ω ≃ₐ[H.E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
    (B : LocBridge l H.E Ω Gw O) :
    B.Kw.1 ≤ IntermediateField.adjoin ℚ_[l] {x : Om l | x ^ Nat.lcm l H.condN = 1} :=
  le_roots_of_dense H (B.j.comp (algebraMap H.E Ω)) B.Kw (lcm_ne_zero H) (Nat.dvd_lcm_right _ _) B.j_dense
end UpperTheory.KStar.Cyc
