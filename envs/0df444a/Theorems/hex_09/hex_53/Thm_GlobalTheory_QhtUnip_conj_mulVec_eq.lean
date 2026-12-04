-- Prove2me | Theorems.hex_09.hex_53.Thm_GlobalTheory_QhtUnip_conj_mulVec_eq
-- name    : GlobalTheory.QhtUnip.conj_mulVec_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:05:21.448705+00:00
-- url     : https://prove2.me/theorems/095373cd-8939-59cf-bd24-1c3557fba272
-- title:
--   Qht Unip: conj mul Vec eq
-- statement:
--   The Qht Unip construction uses the conj mul Vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordsHeisenberg.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordsHeisenberg.lean#L23-L26

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_e0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetAdaptedBasisStatement
import Definitions.hex_76.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsPreserveGramMatrixStatement
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisMulHeisStatement
import Definitions.hex_b5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsMultiplicativeConjugationStatement
import Definitions.hex_cd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordsHeisenberg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.QhtUnip.conj_mulVec_eq {n : ℕ} {P M : Matrix (Fin n) (Fin n) (AE F E)} (hP : IsUnit P.det)
    {v v' : Fin n → AE F E} (h : M *ᵥ (P *ᵥ v) = P *ᵥ v') : (P⁻¹ * M * P) *ᵥ v = v' := by sorry
