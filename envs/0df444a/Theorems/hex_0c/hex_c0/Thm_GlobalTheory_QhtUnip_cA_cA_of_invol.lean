-- Prove2me | Theorems.hex_0c.hex_c0.Thm_GlobalTheory_QhtUnip_cA_cA_of_invol
-- name    : GlobalTheory.QhtUnip.cA_cA_of_invol
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:05:21.705042+00:00
-- url     : https://prove2.me/theorems/0cc04791-21f9-5d75-a399-ba4a37ddc901
-- title:
--   Qht Unip: c A c A of invol
-- statement:
--   The Qht Unip construction uses the c A c A of invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCoordsFormula.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCoordsFormula.lean#L10-L16

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_76.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsPreserveGramMatrixStatement
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCoordsFormula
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
open GlobalTheory GlobalTheory.QhtUnip

theorem GlobalTheory.QhtUnip.cA_cA_of_invol {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ e, σ (σ e) = e) (z : AE F E) : cA σ (cA σ z) = z := by sorry
