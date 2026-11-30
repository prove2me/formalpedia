-- Prove2me | Theorems.hex_47.hex_39.Thm_GlobalTheory_FiniteKilled_pt_inj
-- name    : GlobalTheory.FiniteKilled.pt_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:02.849072+00:00
-- url     : https://prove2.me/theorems/473936c3-cae8-41d9-899b-df469a9a58a5
-- title:
--   Finite Killed: pt inj
-- statement:
--   The Finite Killed construction uses the pt inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSubgroupKilledNearPointOfFibre.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSubgroupKilledNearPointOfFibre.lean#L44-L49

import Mathlib
import Definitions.hex_f6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowSubNsmulMemAugIdealSq
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalSequenceContinuityAll
import Definitions.hex_46.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNotMemSmulEqZeroOfSubmodule
import Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSubgroupKilledNearPointOfFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteKilled
variable {S' : Scheme.{0}} {A B : CommRingCat.{0}} (jU : Spec A ⟶ S') {Z : Over S'}
  (jW : Spec B ⟶ Z.left) (φ : A ⟶ B)
variable {jU jW φ}

theorem GlobalTheory.FiniteKilled.pt_inj (hc : Spec.map φ ≫ jU = jW ≫ Z.hom) [IsOpenImmersion jW] {G : Over S'} (i : Z ⟶ G)
    [Mono i] {R : CommRingCat.{0}} {χ : A ⟶ R} (ψ ψ' : B ⟶ R) (h : φ ≫ ψ = χ) (h' : φ ≫ ψ' = χ)
    (e : pt hc ψ h ≫ i = pt hc ψ' h' ≫ i) : ψ = ψ' := by sorry
