-- Prove2me | Theorems.hex_34.hex_3a.Thm_GlobalTheory_GroupBplus_Aff_OrdGen_exists_eval
-- name    : GlobalTheory.GroupBplus.Aff.OrdGen.exists_eval
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T03:06:21.416946+00:00
-- url     : https://prove2.me/theorems/343a1078-0b40-510a-ab15-05240561e368
-- title:
--   Ord Gen: exists eval
-- statement:
--   The Ord Gen construction uses the exists eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfEvalEq.lean#L29-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfEvalEq.lean#L29-L72

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_b5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTorsionPrechartCoverStatement
import Definitions.hex_f0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOrderFiniteProjectiveStatement
import Definitions.hex_6a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfEvalEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.OrdGen

theorem GlobalTheory.GroupBplus.Aff.OrdGen.exists_eval {R K T : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Finite T]
    (S : Subalgebra R (T → K)) (hS : ∀ f : T → K, ∃ r : R, r ≠ 0 ∧ r • f ∈ S) (φ : S →ₐ[R] K) :
    ∃ x : T, ∀ a : S, φ a = (a : T → K) x := by sorry
