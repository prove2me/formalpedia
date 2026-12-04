-- Prove2me | Theorems.hex_44.hex_96.Thm_GlobalTheory_WeylDimBound_dim_eq_weylDim
-- name    : GlobalTheory.WeylDimBound.dim_eq_weylDim
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:31:23.639116+00:00
-- url     : https://prove2.me/theorems/4496922f-7f2e-5781-8990-3625ccb1d67e
-- title:
--   Weyl Dim Bound: dim eq weyl Dim
-- statement:
--   The Weyl Dim Bound construction uses the dim eq weyl Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylDimFormulaDualityBound.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylDimFormulaDualityBound.lean#L13-L15

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_3f.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PbSmithLam
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_12.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylDimFormulaDualityBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
open GlobalTheory GlobalTheory.WeylDimBound

theorem GlobalTheory.WeylDimBound.dim_eq_weylDim (n : ℕ) (la : Fin n → ℕ) (hla : Antitone la) :
    (GlobalTheory.DualWeyl.dim la : ℚ) = Formalism.CountingSumsFrames.weylDim n (fun i => (la i : ℤ)) := by sorry
