-- Prove2me | Theorems.hex_47.hex_22.Thm_GlobalTheory_MidBlockCell_isSmoothChar_pairChar
-- name    : GlobalTheory.MidBlockCell.isSmoothChar_pairChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:56.93459+00:00
-- url     : https://prove2.me/theorems/472272c7-cede-5d75-95db-008fa468285e
-- title:
--   Mid Block Cell: is Smooth Char pair Char
-- statement:
--   The Mid Block Cell construction uses the is Smooth Char pair Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetInducedCharFiltration.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetInducedCharFiltration.lean#L58-L64

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_1c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientTwistFiltrationStatement
import Definitions.hex_e5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationSigmaEquivReindexStatement
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixRelativeModulusStatement
import Definitions.hex_91.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusMiddleBlockDetStatement
import Definitions.hex_c4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairInducedTwistEquivStatement
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairInducedEquivProdStatement
import Definitions.hex_2e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetInducedCharFiltration
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.MidBlockCell
open GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock

theorem GlobalTheory.MidBlockCell.isSmoothChar_pairChar {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (b : Fin 2 → ℕ) {χ : Fin 2 → kˣ →* ℂˣ} (hχ : ∀ j, IsSmoothChar (χ j)) :
    IsSmoothChar (pairChar k b χ) := by sorry
