-- Prove2me | Theorems.hex_2f.hex_d7.Thm_GlobalTheory_EvExtend_exists_ext
-- name    : GlobalTheory.EvExtend.exists_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:35:00.403606+00:00
-- url     : https://prove2.me/theorems/2fd713fe-b304-530d-bd32-57cc437251ed
-- title:
--   Ev Extend: exists ext
-- statement:
--   The Ev Extend construction uses the exists ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdeleEmbeddingExtension.lean#L63-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdeleEmbeddingExtension.lean#L63-L86

import Mathlib
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
import Definitions.hex_68.hex_3b.Def_ReciprocityTheory_ReductiveGroups_LatticeEmbeddings_IotaPlace
import Definitions.hex_a0.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdeleEmbeddingExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ee.hex_b2.Thm_Formalism_IndefR_FWT_exists_ext
import Theorems.hex_53.hex_58.Thm_Formalism_InvariantFactorPaths_PW_exists_ext
import Theorems.hex_ee.hex_3d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_ext
import Theorems.hex_bf.hex_4c.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_exists_ext
import Theorems.hex_30.hex_6b.Thm_Formalism_MainNotions_GlobalTheoryTheory_JGD_exists_ext
import Theorems.hex_05.hex_81.Thm_GlobalTheory_GoodCharsCompare_exists_ext
import Theorems.hex_64.hex_73.Thm_GlobalTheory_InfTypeLocal_exists_ext
import Theorems.hex_9f.hex_dc.Thm_GlobalTheory_MemLoc_FrobLaws_exists_ext
import Theorems.hex_75.hex_fc.Thm_GlobalTheory_PolyNorm_exists_ext
import Theorems.hex_89.hex_a7.Thm_P2M_Formalism_BasicNotions_Examples__LB_exists_ext_b6f487c55f36

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.EvExtend
variable {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.EvExtend.exists_ext (φ : F →+* PadicAlgCl l) :
    ∃ j : (placeOf φ).adicCompletion F →+* PadicAlgCl l, Continuous j ∧
      (∀ x : F, j (algebraMap F _ x) = φ x) ∧
      (∀ y ∈ (placeOf φ).adicCompletionIntegers F, ‖j y‖ ≤ 1) ∧
      ∀ (K : IntermediateField ℚ_[l] (PadicAlgCl l)), FiniteDimensional ℚ_[l] K → (∀ x, φ x ∈ K) → ∀ y, j y ∈ K := by sorry
