-- Prove2me | Theorems.hex_02.hex_b0.Thm_GlobalTheory_SphTrans_div_conj
-- name    : GlobalTheory.SphTrans.div_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:16:50.733984+00:00
-- url     : https://prove2.me/theorems/02b08705-5639-58a0-8da9-796f205c06dc
-- title:
--   Sph Trans: div conj
-- statement:
--   The Sph Trans construction uses the div conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometryMatchingLatticesMatchesSphericalOps.lean#L92-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometryMatchingLatticesMatchesSphericalOps.lean#L92-L125

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_5c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentPreservesLatticeHat
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchingLatticesMatchesSphericalOps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
open GlobalTheory GlobalTheory.SphTrans
open GlobalTheory.HeckeTrans
variable {R : Type} [CommRing R] {m n : ℕ}

theorem GlobalTheory.SphTrans.div_conj (hr : m = n) {e f : R} {J : Matrix (Fin m) (Fin n) R} {J' : Matrix (Fin n) (Fin m) R}
    {M : Matrix (Fin n) (Fin n) R} {M' : Matrix (Fin m) (Fin m) R} {L : AddSubgroup (Fin n → R)} {L' : AddSubgroup (Fin m → R)}
    (S : AddSubgroup R) (c : ℕ → R) (hef : e * f = e) (h1 : J * J' = 1) (hc : M' * J = J * M)
    (hL : ∀ y, f • y ∈ L ↔ f • J.mulVec y ∈ L') (loc : ∀ y ∈ L, f • y ∈ L) (loc' : ∀ y ∈ L', f • y ∈ L')
    (h : ∃ B : Matrix (Fin n) (Fin n) R, (∀ z : Fin n → R, (∀ i, z i ∈ S) → e • B.mulVec z ∈ L) ∧
      (∀ y ∈ L, ∃ z : Fin n → R, (∀ i, z i ∈ S) ∧ e • y = e • B.mulVec z) ∧
      (∀ y ∈ L, ∃ z : Fin n → R, (∀ i, z i ∈ S) ∧ e • M.mulVec y = e • B.mulVec fun i => c i.1 * z i) ∧
      ∀ z : Fin n → R, (∀ i, z i ∈ S) → ∃ y ∈ L, e • M.mulVec y = e • B.mulVec fun i => c i.1 * z i) :
    ∃ B : Matrix (Fin m) (Fin m) R, (∀ z : Fin m → R, (∀ i, z i ∈ S) → e • B.mulVec z ∈ L') ∧
      (∀ y ∈ L', ∃ z : Fin m → R, (∀ i, z i ∈ S) ∧ e • y = e • B.mulVec z) ∧
      (∀ y ∈ L', ∃ z : Fin m → R, (∀ i, z i ∈ S) ∧ e • M'.mulVec y = e • B.mulVec fun i => c i.1 * z i) ∧
      ∀ z : Fin m → R, (∀ i, z i ∈ S) → ∃ y ∈ L', e • M'.mulVec y = e • B.mulVec fun i => c i.1 * z i := by sorry
