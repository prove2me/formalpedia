-- Prove2me | Theorems.hex_07.hex_60.Thm_GlobalTheory_ParahoricConjugateOpen_conj_one_inf
-- name    : GlobalTheory.ParahoricConjugateOpen.conj_one_inf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:13:03.430459+00:00
-- url     : https://prove2.me/theorems/076048f1-5eb6-5466-af3d-bc250d9822af
-- title:
--   Parahoric Conjugate Open: conj one inf
-- statement:
--   The Parahoric Conjugate Open construction uses the conj one inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexConjParahoric.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexConjParahoric.lean#L48-L51

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_50.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMulMatrixVolumeOpenSubgroupIntegralGLStatement
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockVolumeProdStatement
import Definitions.hex_18.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixEntrywiseProductMeasureUniformizerPowerBoxStatement
import Definitions.hex_4a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwiseStatement
import Definitions.hex_c1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexConjParahoric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition
open GlobalTheory GlobalTheory.ParahoricConjugateOpen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ParahoricConjugateOpen.conj_one_inf {G : Type} [Group G] (H : Subgroup G) :
    (H.map (MulAut.conj (1 : G)).toMonoidHom ⊓ H : Subgroup G) = H := by sorry
