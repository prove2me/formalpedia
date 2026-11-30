-- Prove2me | Theorems.hex_38.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_tensor_iff
-- name    : GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.tensor_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:00:17.326214+00:00
-- url     : https://prove2.me/theorems/38859da9-b3ce-5ee0-ba46-09d209d432ba
-- title:
--   Translate Eq: tensor iff
-- statement:
--   The Translate Eq construction uses the tensor iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsTensorOrderOfCover.lean#L353-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsTensorOrderOfCover.lean#L353-L360

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
omit [IsDomain R] [CommGroup T]

theorem GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.tensor_iff {R' : Type} [CommRing R'] [Algebra R R'] (A : Subalgebra R (T → R))
    (A' : Subalgebra R' (T → R')) :
    (∃ e : R' ⊗[R] A ≃ₐ[R'] A', ∀ (a : A) (t : T), (e (1 ⊗ₜ a)).1 t = algebraMap R R' (a.1 t)) ↔
      IsTensorOrder A A' := by sorry
