-- Prove2me | Theorems.hex_07.hex_5c.Thm_GlobalTheory_SkewSelfDual_hform_symm
-- name    : GlobalTheory.SkewSelfDual.hform_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:00:30.058781+00:00
-- url     : https://prove2.me/theorems/075ce8f7-d894-5a11-a983-4676c2d71ed6
-- title:
--   Skew Self Dual: hform symm
-- statement:
--   The Skew Self Dual construction uses the hform symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianFormIntegralLatticeExists.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianFormIntegralLatticeExists.lean#L36-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
import Definitions.hex_0b.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianFormIntegralLatticeExists
import Theorems.hex_e1.hex_a8.Thm_GlobalTheory_ClassParam_hform_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SkewSelfDual
open GlobalTheory.ModularLattice
open scoped nonZeroDivisors
variable {E : Type} [Field E] (σ : E →+* E) {d : ℕ} (H : Matrix (Fin d) (Fin d) E)

theorem GlobalTheory.SkewSelfDual.hform_symm (hσ : ∀ x, σ (σ x) = x) (hH : ∀ i j, σ (H j i) = H i j) (x y : Fin d → E) :
    Formalism.UG.hform σ H y x = σ (Formalism.UG.hform σ H x y) := by sorry
