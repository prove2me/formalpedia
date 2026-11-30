-- Prove2me | Theorems.hex_0f.hex_72.Thm_P2M_GlobalTheory_mem_range_of_AIC_of_eval__eq_zero_53481e633fd1
-- name    : P2M_GlobalTheory_mem_range_of_AIC_of_eval__eq_zero_53481e633fd1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:40:59.07225+00:00
-- url     : https://prove2.me/theorems/0f7259c9-ffe1-5cf7-8e22-3ca2b6998370
-- title:
--   P2 M Global Theory mem range of AIC of eval  eq zero 53481e633fd1: P2 M Global Theory mem range of AIC of eval  eq zero 53481e633fd1
-- statement:
--   The P2 M Global Theory mem range of AIC of eval  eq zero 53481e633fd1 construction uses the P2 M Global Theory mem range of AIC of eval  eq zero 53481e633fd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRetractionOfMonicPolynomialsHaveRoots.lean#L12-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRetractionOfMonicPolynomialsHaveRoots.lean#L12-L42

import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRetractionOfMonicPolynomialsHaveRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory
open Polynomial

theorem P2M_GlobalTheory_mem_range_of_AIC_of_eval__eq_zero_53481e633fd1 {T L : Type} [CommRing T] [CommRing L] [IsDomain L]
    (hA : AIC T) (f : T →+* L) (x : L) :
    ∀ (n : ℕ) (p : T[X]), p.natDegree = n → p.Monic → p.eval₂ f x = 0 → x ∈ Set.range f := by sorry

alias «GlobalTheory».«mem_range_of_AIC_of_eval₂_eq_zero» := P2M_GlobalTheory_mem_range_of_AIC_of_eval__eq_zero_53481e633fd1
