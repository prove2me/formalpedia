-- Prove2me | Theorems.hex_0b.hex_c1.Thm_GlobalTheory_CrysCharJumps_hasJumps_mul
-- name    : GlobalTheory.CrysCharJumps.hasJumps_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:02:51.512716+00:00
-- url     : https://prove2.me/theorems/0bc16ec8-ce54-59fe-b963-16ce86c98f01
-- title:
--   Crys Char Jumps: has Jumps mul
-- statement:
--   The Crys Char Jumps construction uses the has Jumps mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineCharactersGivenJumpsUnramifiedTwists.lean#L47-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineCharactersGivenJumpsUnramifiedTwists.lean#L47-L71

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_0e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShift
import Definitions.hex_51.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysInvAndHodgeTateJumpsNegStatement
import Definitions.hex_f9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallineCharJumpOneStatement
import Definitions.hex_d4.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedCharIsCrystallineHodgeTateZeroStatement
import Definitions.hex_24.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharactersGivenJumpsUnramifiedTwists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.CrysCharJumps
open Classical
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K LL : FinExt l)
variable {P K LL}

theorem GlobalTheory.CrysCharJumps.hasJumps_mul (hT : LocTied l P AI) {χ ψ : ↥(GK K) →* (↥(OL LL))ˣ}
    {f g : (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) → ℤ} (hχ : HasJumps P K LL χ f) (hψ : HasJumps P K LL ψ g) :
    HasJumps P K LL (χ * ψ) (f + g) := by sorry
