-- Prove2me | Theorems.hex_2a.hex_ec.Thm_GlobalTheory_WeilL2Words_list_sum_ne_top
-- name    : GlobalTheory.WeilL2Words.list_sum_ne_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T11:06:09.094372+00:00
-- url     : https://prove2.me/theorems/2aecac10-38de-58a9-b07a-f33afb9545e3
-- title:
--   Weil L2 Words: list sum ne top
-- statement:
--   The Weil L2 Words construction uses the list sum ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilTransportArchimedeanSliceSobolevBounds.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilTransportArchimedeanSliceSobolevBounds.lean#L46-L51

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_33.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFiniteDimFinitePartsWeilOperatorsStatement
import Definitions.hex_2f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchDerivativeKeepsSumsFixedFinitePartsStatement
import Definitions.hex_33.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepDerivativeLawOfL2IsometricStatement
import Definitions.hex_cc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicDualBasisIntegralStatement
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzL2WordBoundExistsStatement
import Definitions.hex_cd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteL2ABoundWordsStatement
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2ATransportGramTransposeStatement
import Definitions.hex_23.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedArchHeisenbergDirectionsContinuousStatement
import Definitions.hex_5b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStandardArchimedeanAddCharOfStandardCharStatement
import Definitions.hex_51.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilTransportArchimedeanSliceSobolevBounds
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
noncomputable section
open MeasureTheory
open GlobalTheory GlobalTheory.WeilL2Words
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.WeilL2Words.list_sum_ne_top {l : List ENNReal} (h : ∀ a ∈ l, a ≠ ⊤) : l.sum ≠ ⊤ := by sorry
