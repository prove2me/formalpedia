-- Prove2me | Theorems.hex_27.hex_ba.Thm_GlobalTheory_AV_AbVar_isIsogeny_and_deg_eq_norm_pow
-- name    : GlobalTheory.AV.AbVar.isIsogeny_and_deg_eq_norm_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:19:54.580296+00:00
-- url     : https://prove2.me/theorems/27ba03a8-c0a5-56c0-801e-eea8c8ceada1
-- title:
--   Ab Var: is Isogeny and deg eq norm pow
-- statement:
--   The Ab Var construction uses the is Isogeny and deg eq norm pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormNatAbsEqMinpolyCoeffZeroPow.lean#L95-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormNatAbsEqMinpolyCoeffZeroPow.lean#L95-L125

import Mathlib
import Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FrobFieldExists
import Definitions.hex_3f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndCharpolyTateDetDegreeTraceStatement
import Definitions.hex_de.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleFreeFinrankTwoMulDim
import Definitions.hex_0d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyDvdPowFinrankOfAevalEqZero
import Definitions.hex_49.hex_83.Def_ReciprocityTheory_ReductiveGroups_Lattices_LatUnrCharA
import Definitions.hex_ab.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormNatAbsEqMinpolyCoeffZeroPow
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial NumberField IsDedekindDomain AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.HT
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.isIsogeny_and_deg_eq_norm_pow : ∀ (k : Type) [Field k] (A : AbVar k) (F : Type) [Field F] [NumberField F]
    (ι : 𝓞 F →+* End A) (d : ℕ), 2 * A.dim = d * Module.finrank ℚ F → ∀ x : 𝓞 F, x ≠ 0 →
      IsIsogeny (A := A) (B := A) (ι x) ∧ deg (A := A) (B := A) (ι x) = (Algebra.norm ℤ x).natAbs ^ d := by sorry
