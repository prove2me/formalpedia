-- Prove2me | Theorems.hex_21.hex_fc.Thm_GlobalTheory_SummandJumps_local_core
-- name    : GlobalTheory.SummandJumps.local_core
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:18.205062+00:00
-- url     : https://prove2.me/theorems/21fcf401-2e7c-54e0-ae6b-7bc52b2fbc16
-- title:
--   Summand Jumps: local core
-- statement:
--   The Summand Jumps construction uses the local core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineSummandAndDualFromInverseCharacterTwi.lean#L174-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineSummandAndDualFromInverseCharacterTwi.lean#L174-L217

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_f5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingMapsIntoGoodExtension
import Definitions.hex_5c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsOfConjugatesMem
import Definitions.hex_60.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysIffOfTwist
import Definitions.hex_e9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBcrisBasicTheoremsProofStatement
import Definitions.hex_81.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirectSumDeRhamCrystallineJumpsAddStatement
import Definitions.hex_07.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycZpowCrysDRJumpStatement
import Definitions.hex_8f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NegCycPowerBlockCrysDeRhamJumpsStatement
import Definitions.hex_a2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocChiEpsU
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepresentationHomFiniteDimensionalStatement
import Definitions.hex_0d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSummandAndDualFromInverseCharacterTwi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SummandJumps

theorem GlobalTheory.SummandJumps.local_core (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (hT : LocTied l P AI)
    (K LL : FinExt l) (hs : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = Module.finrank ℚ_[l] ↥K.1)
    {n r t : ℕ} (M : ↥(GK K) →* Matrix (Fin n) (Fin n) ↥LL.1)
    (W T : ↥(GK K) →* Matrix (Fin r) (Fin r) ↥LL.1)
    (e : (Fin n → ↥LL.1) ≃ₗ[↥LL.1] ((Fin r → ↥LL.1) × (Fin t → ↥LL.1)))
    (he : ∀ g u, e ((M g).mulVec u) = ((W g).mulVec (e u).1, fun c : Fin t =>
      (((cycLL (P.PD K) ↥LL.1 g)⁻¹ ^ (c : ℕ) : (↥LL.1)ˣ) : ↥LL.1) * (e u).2 c))
    (hTW : ∀ g, T g = ((cycLL (P.PD K) ↥LL.1 g : (↥LL.1)ˣ) : ↥LL.1) • (W g⁻¹).transpose) :
    (IsCrys (P.PD K) (matRep M) → IsCrys (P.PD K) (matRep W) ∧ IsCrys (P.PD K) (matRep T)) ∧
    (IsDR (P.PD K) (matRep M) → IsDR (P.PD K) (matRep W) ∧ IsDR (P.PD K) (matRep T) ∧
      ∀ (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (a : ℤ),
        multV (P.PD K) (matRep W) τ a =
          multV (P.PD K) (matRep M) τ a - (if 0 ≤ a ∧ a < (t : ℤ) then 1 else 0) ∧
        multV (P.PD K) (matRep T) τ a = multV (P.PD K) (matRep W) τ (-a - 1)) := by sorry
