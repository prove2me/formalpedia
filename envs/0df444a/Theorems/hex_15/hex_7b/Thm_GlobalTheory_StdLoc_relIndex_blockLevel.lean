-- Prove2me | Theorems.hex_15.hex_7b.Thm_GlobalTheory_StdLoc_relIndex_blockLevel
-- name    : GlobalTheory.StdLoc.relIndex_blockLevel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:15:15.397355+00:00
-- url     : https://prove2.me/theorems/157b91cc-b2c2-5b96-8111-ea78fe3920ea
-- title:
--   Std Loc: rel Index block Level
-- statement:
--   The Std Loc construction uses the rel Index block Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexBlockLevel.lean#L76-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexBlockLevel.lean#L76-L131

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_00.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowBlockIndicatorFromLtIff
import Definitions.hex_50.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReductionMaxLevelUnitaryModIdealStatement
import Definitions.hex_27.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLevelUnitaryCongrModIdealStatement
import Definitions.hex_39.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardGLRingOfIntegersQuotientProdFactorsStatement
import Definitions.hex_3a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardBlockParabolicSubgroupGLStatement
import Definitions.hex_54.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexBlockLevel
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_b7.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_count

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
noncomputable section
open GlobalTheory GlobalTheory.StdLoc
open UniqueFactorizationMonoid

theorem GlobalTheory.StdLoc.relIndex_blockLevel {D : D7} {δ t0 : ℂ} {Q : ℕ} (P : Pair D ⊤ δ t0 Q) (𝔪 : Ideal (𝓞 D.host.E)) (a : ℕ)
    (h𝔪 : 𝔪 ≠ ⊥) (hcop : 𝔪 ⊔ D.host.conj • 𝔪 = ⊤) (ha : a ≤ P.d) (hJ : IsBlockLevel P 𝔪 a) :
    ((P.J.relIndex (intG D P.d) : ℕ) : ℝ) = ∏ w ∈ (normalizedFactors 𝔪).toFinset,
      blockIdx (Ideal.absNorm w : ℝ) ((normalizedFactors 𝔪).count w) a (P.d - a) := by sorry
