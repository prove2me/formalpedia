-- Prove2me | Theorems.hex_03.hex_f3.Thm_GlobalTheory_OriginPrimes_origin_primes
-- name    : GlobalTheory.OriginPrimes.origin_primes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:44:53.293844+00:00
-- url     : https://prove2.me/theorems/03f3c1b8-35b3-5724-9e35-98f541644af1
-- title:
--   Origin Primes: origin primes
-- statement:
--   The Origin Primes construction uses the origin primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HopfOrdersOfZmodPExtremes.lean#L15-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HopfOrdersOfZmodPExtremes.lean#L15-L74

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_53.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIsLocalRingOfUniquePrimeOverStatement
import Definitions.hex_18.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLocalizationAtPrimeIsDomainOfIsLocalRingEtStatement
import Definitions.hex_50.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubMemMaximalIdealEtaleOverOriginStatement
import Definitions.hex_00.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalLocalDomainOverHenselianPrimeStatement
import Definitions.hex_a9.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdealUniquePrimeOver
import Definitions.hex_5b.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorKernelMemMapIdeal
import Definitions.hex_93.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HopfOrdersOfZmodPExtremes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.OriginPrimes

theorem GlobalTheory.OriginPrimes.origin_primes : ∀ (A' : Type) [CommRing A'] [HenselianLocalRing A'] [IsSepClosed (ResidueField A')]
    (𝔭 : Ideal A') [𝔭.IsPrime] (E : Type) [CommRing E] [Algebra (Polynomial A') E]
    [Algebra.Etale (Polynomial A') E] (Q : Ideal E) [Q.IsPrime],
    Q.comap (algebraMap (Polynomial A') E) = GlobalTheory.KeyOriginCut.originIdeal A' →
    (𝔭.map ((algebraMap (Polynomial A') (Localization.AtPrime Q)).comp Polynomial.C)).IsPrime := by sorry
