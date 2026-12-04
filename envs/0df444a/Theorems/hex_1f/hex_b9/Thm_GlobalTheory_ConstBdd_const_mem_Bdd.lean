-- Prove2me | Theorems.hex_1f.hex_b9.Thm_GlobalTheory_ConstBdd_const_mem_Bdd
-- name    : GlobalTheory.ConstBdd.const_mem_Bdd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:15:42.203076+00:00
-- url     : https://prove2.me/theorems/1fb91dee-45a9-5ea2-8469-45ee9b4d2bd6
-- title:
--   Const Bdd: const mem Bdd
-- statement:
--   The Const Bdd construction uses the const mem Bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstMemBoundedAdeles.lean#L10-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstMemBoundedAdeles.lean#L10-L28

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_77.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstMemBoundedAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.ConstBdd

theorem GlobalTheory.ConstBdd.const_mem_Bdd (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ι : Type)
    (e : E) : (fun _ : ι => inclR (F := F) (AF F) e) ∈ Bdd F E ι := by sorry
