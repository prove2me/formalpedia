-- Prove2me | Theorems.hex_28.hex_b7.Thm_GlobalTheory_SeeResAt_resOf_frame
-- name    : GlobalTheory.SeeResAt.resOf_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:36:23.06646+00:00
-- url     : https://prove2.me/theorems/28b72032-fd46-5dbd-9353-0c39bf2ee0a4
-- title:
--   See Res At: res Of frame
-- statement:
--   The See Res At construction uses the res Of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueLevelCharacterArgumentAtTypePlace.lean#L72-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueLevelCharacterArgumentAtTypePlace.lean#L72-L106

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CPAsIdeal
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_5b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesOverNormAndCoverWithConjugates
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueLevelCharacterArgumentAtTypePlace
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
noncomputable section
open GlobalTheory GlobalTheory.SeeResAt
open Classical Matrix GlobalTheory.SeeConjChar
variable {A κ : Type} [CommRing A] [CommRing κ] {S : Subring A} (π : S →+* κ)

theorem GlobalTheory.SeeResAt.resOf_frame {n : ℕ} (φ : (Fin n → A) →ₗ[A] A) (β : GL (Fin n) A)
    (hφ : ∀ v : Fin n → A, (∀ i, ((β⁻¹).val *ᵥ v) i ∈ S) → φ v ∈ S) (w : Fin n → Fin n → A)
    (hw : ∀ i j, ∃ hm : ((β⁻¹).val *ᵥ w j) i ∈ S, π ⟨_, hm⟩ = if i = j then 1 else 0)
    (y : Matrix (Fin n) (Fin n) S) (j : Fin n) :
    resOf π (φ ((β.val * y.map S.subtype * (β⁻¹).val) *ᵥ w j)) = ∑ l, resOf π (φ (w l)) * π (y l j) := by sorry
