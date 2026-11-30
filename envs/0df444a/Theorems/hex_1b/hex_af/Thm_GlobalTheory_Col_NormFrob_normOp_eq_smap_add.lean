-- Prove2me | Theorems.hex_1b.hex_af.Thm_GlobalTheory_Col_NormFrob_normOp_eq_smap_add
-- name    : GlobalTheory.Col.NormFrob.normOp_eq_smap_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:53:50.158451+00:00
-- url     : https://prove2.me/theorems/1baf9d56-637a-48f2-b1e7-a1037a3c64f7
-- title:
--   Norm Frob: norm Op eq smap add
-- statement:
--   The Norm Frob construction uses the norm Op eq smap add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOfRedEqZero.lean#L88-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOfRedEqZero.lean#L88-L127

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_3e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOfRedEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.NormFrob
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]

theorem GlobalTheory.Col.NormFrob.normOp_eq_smap_add (σ : R ≃+* R) (hfl : FrobLift R p σ)
    (b : @Module.Basis (Fin p) (PowerSeries R) (PowerSeries R) _ _
      ((phi (R := R) p hp.out.pos).toRingHom.toAlgebra.toModule)) (h : PowerSeries R) :
    ∃ r : PowerSeries R, normOp p h = smap σ h + (p : PowerSeries R) * r := by sorry
