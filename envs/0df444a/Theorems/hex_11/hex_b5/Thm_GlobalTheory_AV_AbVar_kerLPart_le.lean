-- Prove2me | Theorems.hex_11.hex_b5.Thm_GlobalTheory_AV_AbVar_kerLPart_le
-- name    : GlobalTheory.AV.AbVar.kerLPart_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:36:21.448886+00:00
-- url     : https://prove2.me/theorems/11b54f25-dee1-5816-b48b-daa35a0d0dc4
-- title:
--   Ab Var: ker LPart le
-- statement:
--   The Ab Var construction uses the ker LPart le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardLPowerTorsionKernelEqLPartIsogenyDegree.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardLPowerTorsionKernelEqLPartIsogenyDegree.lean#L39-L40

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyCompIffAndDegreeMulStatement
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotDvdDegOfNoTorsionInKernelStatement
import Definitions.hex_b0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffFiniteKerStatement
import Definitions.hex_24.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFlatFinrankStatement
import Definitions.hex_00.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveIffPtMapSurjectiveStatement
import Definitions.hex_94.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientOfGaloisStableFiniteSubgroupStatement
import Definitions.hex_75.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLPowerTorsionKernelEqLPartIsogenyDegree
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar
variable {K : Type} [Field K]

theorem GlobalTheory.AV.AbVar.kerLPart_le (l : ℕ) {A B : AbVar K} (f : A ⟶ B) : kerLPart l f ≤ (ptMap f).ker := by sorry
