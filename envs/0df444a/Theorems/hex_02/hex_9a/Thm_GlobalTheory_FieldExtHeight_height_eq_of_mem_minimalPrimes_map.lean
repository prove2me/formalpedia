-- Prove2me | Theorems.hex_02.hex_9a.Thm_GlobalTheory_FieldExtHeight_height_eq_of_mem_minimalPrimes_map
-- name    : GlobalTheory.FieldExtHeight.height_eq_of_mem_minimalPrimes_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:33:08.925606+00:00
-- url     : https://prove2.me/theorems/029a37a9-5acf-44df-b654-eb5f0964ac7a
-- title:
--   Field Ext Height: height eq of mem minimal Primes map
-- statement:
--   The Field Ext Height construction uses the height eq of mem minimal Primes map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightEqOfMemMinimalPrimesMap.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightEqOfMemMinimalPrimesMap.lean#L9-L37

import Mathlib
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_40.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightMaximalLePrimeAddDim
import Definitions.hex_08.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightEqOfMemMinimalPrimesMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldExtHeight
open ReciprocityTheory.CA TensorProduct

theorem GlobalTheory.FieldExtHeight.height_eq_of_mem_minimalPrimes_map {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S] (𝔭 : Ideal R) [𝔭.IsPrime]
    (Q : Ideal S) (hQ : Q ∈ (𝔭.map (algebraMap R S)).minimalPrimes) :
    Q.height = 𝔭.height := by sorry
