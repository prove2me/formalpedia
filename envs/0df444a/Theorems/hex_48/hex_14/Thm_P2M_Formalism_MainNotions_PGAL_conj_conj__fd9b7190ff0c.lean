-- Prove2me | Theorems.hex_48.hex_14.Thm_P2M_Formalism_MainNotions_PGAL_conj_conj__fd9b7190ff0c
-- name    : P2M_Formalism_MainNotions_PGAL_conj_conj__fd9b7190ff0c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:39.232269+00:00
-- url     : https://prove2.me/theorems/4814ccc6-ecd0-5fd2-9d6c-c00e1c38c0a9
-- title:
--   P2 M Formalism Main Notions PGAL conj conj  fd9b7190ff0c: P2 M Formalism Main Notions PGAL conj conj  fd9b7190ff0c
-- statement:
--   The P2 M Formalism Main Notions PGAL conj conj  fd9b7190ff0c construction uses the P2 M Formalism Main Notions PGAL conj conj  fd9b7190ff0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GoodPartEigenspaceKernelSplitting.lean#L499-L500
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GoodPartEigenspaceKernelSplitting.lean#L499-L500

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PGAL
open Formalism.BasicNotions NumberField
attribute [instance] CjDat.iMt CjDat.iMti CjDat.iMtf CjDat.iMj CjDat.iMji CjDat.iMjf
variable (D : D7) (L : SizeData₂ D) (Z : DivX D) (Y : Loc D Z) (Cj : CjFam D)

theorem P2M_Formalism_MainNotions_PGAL_conj_conj__fd9b7190ff0c (s : D.what₂.LL →+* ℂ) : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate s) = s := by sorry

alias «Formalism».«MainNotions».«PGAL».«conj_conj'» := P2M_Formalism_MainNotions_PGAL_conj_conj__fd9b7190ff0c
