-- Prove2me | solution 1 for GlobalTheory.QPic.pic0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:11:17.773158+00:00
-- url     : https://prove2.me/submissions/1037afa6-2278-452d-8da3-7773718335fa

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_3c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicLocalizationStrictHenselisationNoTorsion
import Definitions.hex_71.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIndEtaleIsDomainIsIntegrallyClosed
import Definitions.hex_13.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicEqOneOfForallPrimeMaximalStatement
import Definitions.hex_41.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndEtalePrimeComparison
import Definitions.hex_8c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicGenericFibreQuotientStrictHenselisationNoTors
import Theorems.hex_c9.hex_d8.Thm_GlobalTheory_T_pic_eq_one_of_forall_prime_maximal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.QPic
namespace GlobalTheory.QPic
theorem _root_.solution : ∀ (R : Type) [CommRing R], (∀ P : Ideal R, P.IsPrime → P.IsMaximal) → ∀ c : CommRing.Pic R, c = 1 := GlobalTheory.T.pic_eq_one_of_forall_prime_maximal
end GlobalTheory.QPic
