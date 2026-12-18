-- Prove2me | Theorems.hex_1e.hex_69.Thm_GlobalTheory_CocInt_mat_mul
-- name    : GlobalTheory.CocInt.mat_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:31:54.430855+00:00
-- url     : https://prove2.me/theorems/1e6974c7-ea15-5ea1-b60a-7ed79f838212
-- title:
--   Coc Int: mat mul
-- statement:
--   The Coc Int construction uses the mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisCocycleIntegralAfterScaling.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisCocycleIntegralAfterScaling.lean#L50-L51

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_e1.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoefficientRingFiniteExtensionPadicStatement
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisCocycleIntegralAfterScaling
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_9e.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MatrixSubsetMeasurability_mat_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.CocInt
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CocInt.mat_mul (W : R2 Ω l) (a b : G ℚ Ω) : mat W (a * b) = mat W a * mat W b := by sorry
