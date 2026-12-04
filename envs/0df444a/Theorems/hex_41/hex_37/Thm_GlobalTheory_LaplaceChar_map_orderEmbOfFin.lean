-- Prove2me | Theorems.hex_41.hex_37.Thm_GlobalTheory_LaplaceChar_map_orderEmbOfFin
-- name    : GlobalTheory.LaplaceChar.map_orderEmbOfFin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:45:39.64674+00:00
-- url     : https://prove2.me/theorems/41377df9-126a-5865-bd27-a4ea2ccf1fb6
-- title:
--   Laplace Char: map order Emb Of Fin
-- statement:
--   The Laplace Char construction uses the map order Emb Of Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterLaplaceFactorisation.lean#L161-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterLaplaceFactorisation.lean#L161-L165

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_3c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SqChar
import Definitions.hex_77.hex_8a.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_Branch
import Definitions.hex_a0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeylNumeratorLaplace
import Definitions.hex_98.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjSubMulNegMulOfNormOne
import Definitions.hex_4a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjDiagonal
import Definitions.hex_34.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLaplaceFactorisation
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LaplaceChar
open ReciprocityTheory.ChartRestriction.TR.Weyl

theorem GlobalTheory.LaplaceChar.map_orderEmbOfFin {n k : ℕ} (s : Finset (Fin n)) (h : s.card = k) (F : Fin n → ℂ) :
    (Finset.univ.val.map fun i : Fin k => F (s.orderEmbOfFin h i)) = s.val.map F := by sorry
