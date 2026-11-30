-- Prove2me | Theorems.hex_26.hex_cf.Thm_GlobalTheory_CNorm_first_inequality_sUnits_prime
-- name    : GlobalTheory.CNorm.first_inequality_sUnits_prime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:31:13.76854+00:00
-- url     : https://prove2.me/theorems/26cf6e28-030d-4c3b-b367-0357035bcbe3
-- title:
--   CNorm: first inequality s Units prime
-- statement:
--   The CNorm construction uses the first inequality s Units prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FirstInequalitySUnitsPrimeDegree.lean#L80-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FirstInequalitySUnitsPrimeDegree.lean#L80-L174

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HerbrandPrimeOrderStatement
import Definitions.hex_48.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CyclicKummerNormFixedHilbert90Statement
import Definitions.hex_b9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsKum
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_KummerGalois
import Definitions.hex_d5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PrimeMulCardPlacesLeCardOverKummerStatement
import Definitions.hex_28.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPlaceValuationAut
import Definitions.hex_42.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_Hilbert90SUnitsKummerStatement
import Definitions.hex_ab.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowsSubgroupOfSelfSPow
import Definitions.hex_42.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HeightOneSpectrumPlacesOverFiniteSet
import Definitions.hex_9a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FirstInequalitySUnitsPrimeDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.first_inequality_sUnits_prime :
    ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (ζ : F) (δ : Fˣ)
      (S : Finset (HeightOneSpectrum (𝓞 F))), p.Prime → IsPrimitiveRoot ζ p → AdmP p F S →
      δ ∈ sUnits F S → (∀ r : F, r ^ p ≠ (δ : F)) →
      (kNorm p (RingHom.id F) (δ : F)).relIndex (sUnits F S) ≠ 0 ∧
        p * (kNorm p (RingHom.id F) (δ : F)).relIndex (sUnits F S) ≤ p ^ tNon p F δ S := by sorry
