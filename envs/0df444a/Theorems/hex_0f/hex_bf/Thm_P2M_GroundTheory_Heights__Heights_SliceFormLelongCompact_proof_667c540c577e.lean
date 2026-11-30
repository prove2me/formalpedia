-- Prove2me | Theorems.hex_0f.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_SliceFormLelongCompact_proof_667c540c577e
-- name    : P2M_GroundTheory_Heights__Heights_SliceFormLelongCompact_proof_667c540c577e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:03:32.173851+00:00
-- url     : https://prove2.me/theorems/0fbf1774-45ba-4e3a-acc1-ee07d1733d40
-- title:
--   P2 M Ground Theory Heights  Heights Slice Form Lelong Compact proof 667c540c577e: P2 M Ground Theory Heights  Heights Slice Form Lelong Compact proof 667c540c577e
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Form Lelong Compact proof 667c540c577e construction uses the P2 M Ground Theory Heights  Heights Slice Form Lelong Compact proof 667c540c577e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceFormLelongCompact.lean#L13-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceFormLelongCompact.lean#L13-L66

import Mathlib
import Definitions.hex_86.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormLelongCompact
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_7b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceComponents
import Definitions.hex_da.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceFormLelongCompactLimit
import Definitions.hex_33.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceFormLelongCompact
import Theorems.hex_16.hex_13.Thm_P2M_GroundTheory_Heights__Heights_ChartMassCompact_proof_637e1cfa7406
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_a4.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ConeLogBound_proof_ab4a666aa1df
import Theorems.hex_e9.hex_30.Thm_P2M_GroundTheory_Heights__Heights_CutOffDominated_proof_e9b099c76968
import Theorems.hex_56.hex_df.Thm_P2M_GroundTheory_Heights__Heights_CutOff_proof_fa25535eea0a
import Theorems.hex_c8.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FsLogSmul_proof_706c8ded022f
import Theorems.hex_1f.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LelongRegularise_proof_dfe9c2a6cf8c
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_b6.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_SliceSectionMass_proof_139e377538c6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Filter Topology Matrix ComplexSets
open scoped ContDiff

theorem P2M_GroundTheory_Heights__Heights_SliceFormLelongCompact_proof_667c540c577e (hSt : StokesOnVariety.Statement) (hLI : LogIntegrable.Statement)
    (hPL : PoincareLelong.Statement) (hCM : ChartMassCompact.Statement) (hI : SliceIdeal.Statement)
    (hC : SliceComponents.Statement) : SliceFormLelongCompact.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceFormLelongCompact».«proof» := P2M_GroundTheory_Heights__Heights_SliceFormLelongCompact_proof_667c540c577e
