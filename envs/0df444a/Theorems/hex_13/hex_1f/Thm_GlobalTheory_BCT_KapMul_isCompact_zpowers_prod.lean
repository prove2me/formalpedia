-- Prove2me | Theorems.hex_13.hex_1f.Thm_GlobalTheory_BCT_KapMul_isCompact_zpowers_prod
-- name    : GlobalTheory.BCT.KapMul.isCompact_zpowers_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:19:18.318924+00:00
-- url     : https://prove2.me/theorems/131f74a9-ad64-586c-9b8a-be7b0825fd2d
-- title:
--   Kap Mul: is Compact zpowers prod
-- statement:
--   The Kap Mul construction uses the is Compact zpowers prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L49-L56

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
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
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
open Topology
variable {G₁ G₂ G : Type} [Group G₁] [Group G₂] [Group G] [TopologicalSpace G₁] [TopologicalSpace G₂]
  [TopologicalSpace G]

theorem GlobalTheory.BCT.KapMul.isCompact_zpowers_prod [T2Space G₁] [T2Space G₂] (x : G₁) (y : G₂) :
    IsCompact (closure (Subgroup.zpowers (x, y) : Set (G₁ × G₂))) ↔
      IsCompact (closure (Subgroup.zpowers x : Set G₁)) ∧ IsCompact (closure (Subgroup.zpowers y : Set G₂)) := by sorry
