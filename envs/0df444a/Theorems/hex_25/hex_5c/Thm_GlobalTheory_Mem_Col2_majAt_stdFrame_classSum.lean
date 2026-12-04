-- Prove2me | Theorems.hex_25.hex_5c.Thm_GlobalTheory_Mem_Col2_majAt_stdFrame_classSum
-- name    : GlobalTheory.Mem.Col2.majAt_stdFrame_classSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:49:09.117492+00:00
-- url     : https://prove2.me/theorems/255c791b-5018-538b-8a7b-39d2d5658cec
-- title:
--   Col2: maj At std Frame class Sum
-- statement:
--   The Col2 construction uses the maj At std Frame class Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LawNormClassSumFock.lean#L70-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LawNormClassSumFock.lean#L70-L83

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_e7.hex_1f.Def_Formalism_LocalToGlobal_Divisibility_ClassSumLemmas
import Definitions.hex_39.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawNormClassSumFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
open scoped ComplexOrder
variable {K : Type} [Field K] [NumberField K] [StarRing K] (C : CSD K)

theorem GlobalTheory.Mem.Col2.majAt_stdFrame_classSum (v : InfinitePlace K) (hv : ∀ a, v.embedding (star a) = starRingEnd ℂ (v.embedding a))
    (hH : (C.H.map v.embedding).PosDef) (x y : C.Forms) :
    Formalism.HermitianLatticesTheory.majAt C.basis (stdFrame C.H) v x y = v.embedding (C.csum x.1 y.1) := by sorry
