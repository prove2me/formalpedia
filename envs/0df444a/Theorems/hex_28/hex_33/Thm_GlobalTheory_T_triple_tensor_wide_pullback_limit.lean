-- Prove2me | Theorems.hex_28.hex_33.Thm_GlobalTheory_T_triple_tensor_wide_pullback_limit
-- name    : GlobalTheory.T.triple_tensor_wide_pullback_limit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T14:56:41.740797+00:00
-- url     : https://prove2.me/theorems/2833a838-3472-5f2d-8b4e-ccf241fef03f
-- title:
--   T: triple tensor wide pullback limit
-- statement:
--   The T construction uses the triple tensor wide pullback limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTensorWidePullbackLimitStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTensorWidePullbackLimitStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTensorWidePullbackLimit
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Definitions.hex_da.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTensorWidePullbackLimitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC GlobalTheory.CechOne
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.triple_tensor_wide_pullback_limit : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B], Nonempty (IsLimit (WidePullbackCone.mk (f := fun _ : Fin (2 + 1) => GlobalTheory.CechOne.fB A B) (Spec.map (CommRingCat.ofHom (algebraMap A (B ⊗[A] (B ⊗[A] B))))) (GlobalTheory.CechOne.y2 A B) (GlobalTheory.CechOne.hy2 A B))) := by sorry
