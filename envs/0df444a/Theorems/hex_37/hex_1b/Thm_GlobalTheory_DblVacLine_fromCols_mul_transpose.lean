-- Prove2me | Theorems.hex_37.hex_1b.Thm_GlobalTheory_DblVacLine_fromCols_mul_transpose
-- name    : GlobalTheory.DblVacLine.fromCols_mul_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:08:36.341489+00:00
-- url     : https://prove2.me/theorems/371bfdea-ae06-590e-ace1-21b7e4402e61
-- title:
--   Dbl Vac Line: from Cols mul transpose
-- statement:
--   The Dbl Vac Line construction uses the from Cols mul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilInertPlaceVacuumEigenfunction.lean#L67-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilInertPlaceVacuumEigenfunction.lean#L67-L92

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_d6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalImageLatticeSupportedAtPlace
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeLocalDarbouxCoordsBounded
import Definitions.hex_b0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalSubgroupFirstProjEqAnnihilator
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceSchwartzBruhatVacuumConditionEqSmul
import Definitions.hex_1e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorLatticeStabiliserRightPreservesVacuu
import Definitions.hex_6f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergLatticeSelfDualEveryFinitePlace
import Definitions.hex_2d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryElementActsLocalOperatorAtPlace
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_b7.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilInertPlaceVacuumEigenfunction
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.DblVacLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblVacLine.fromCols_mul_transpose {n d : ℕ} (X : Spc F E n) (Y : Spc F E d) (v : Pl F)
    (h : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) (AE F E))
    (hh : ∀ z ∈ GlobalTheory.InertDbl.latAtD Y v, h *ᵥ z ∈ GlobalTheory.InertDbl.latAtD Y v)
    {γ₁ γ₂ : Matrix (Fin n) (Fin d) (AE F E)} (h₁ : γ₁ ∈ latAtV X Y v) (h₂ : γ₂ ∈ latAtV X Y v) :
    ∃ δ₁ ∈ latAtV X Y v, ∃ δ₂ ∈ latAtV X Y v, Matrix.fromCols γ₁ γ₂ * hᵀ = Matrix.fromCols δ₁ δ₂ := by sorry
