-- Prove2me | Theorems.hex_01.hex_82.Thm_P2M_GlobalTheory_T_isClosed_unip__b0e5507c5f67
-- name    : P2M_GlobalTheory_T_isClosed_unip__b0e5507c5f67
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:45:19.74232+00:00
-- url     : https://prove2.me/theorems/0182d7fe-7a6f-50ba-8dd7-60d4abe44e0e
-- title:
--   P2 M Global Theory T is Closed unip  b0e5507c5f67: P2 M Global Theory T is Closed unip  b0e5507c5f67
-- statement:
--   The P2 M Global Theory T is Closed unip  b0e5507c5f67 construction uses the P2 M Global Theory T is Closed unip  b0e5507c5f67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedUnipStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedUnipStatement.lean#L9-L10

import Mathlib
import Definitions.hex_35.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedUnip
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_8a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedUnipStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isClosed_unip__b0e5507c5f67 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d d₁ : ℕ) (W : Spc F E d) (H' : Plane E d d₁), IsClosed ((unip σ W H' : Subgroup (UA σ W.J)) : Set (UA σ W.J)) := by sorry

alias «GlobalTheory».«T».«isClosed_unip'» := P2M_GlobalTheory_T_isClosed_unip__b0e5507c5f67
