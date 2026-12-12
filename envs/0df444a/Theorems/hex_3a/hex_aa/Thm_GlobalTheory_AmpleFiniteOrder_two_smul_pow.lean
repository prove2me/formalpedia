-- Prove2me | Theorems.hex_3a.hex_aa.Thm_GlobalTheory_AmpleFiniteOrder_two_smul_pow
-- name    : GlobalTheory.AmpleFiniteOrder.two_smul_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:47:01.952305+00:00
-- url     : https://prove2.me/theorems/3aaa1f8e-30fa-59bc-8893-7f0b2de91d21
-- title:
--   Ample Finite Order: two smul pow
-- statement:
--   The Ample Finite Order construction uses the two smul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidFiniteOrder.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidFiniteOrder.lean#L22-L32

import Mathlib
import Definitions.hex_f2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderSt
import Definitions.hex_05.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianVarietyTorsionFiniteEndomorphismDivisible
import Definitions.hex_4c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAutomorphismPermutationMaxOrderMembers
import Definitions.hex_f2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEffectivePicClassAddIntegral
import Definitions.hex_7a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEffectivePicClassPullbackVeryAmple
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_9d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorTrivialOnFibers
import Definitions.hex_86.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidFiniteOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AmpleRigid
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleFiniteOrder
open GlobalTheory.CechPic GlobalTheory.EffBound

theorem GlobalTheory.AmpleFiniteOrder.two_smul_pow {G M : Type*} [Group G] [AddCommGroup M] (q : G → M) (q1 : q 1 = 0)
    (hq : ∀ x y : G, q (x * y) + q (x * y⁻¹) = q x + q x + q y + q y⁻¹) (ψ : G) (n : ℕ) :
    (2 : ℤ) • q (ψ ^ n) = ((n : ℤ) * (n + 1)) • q ψ + ((n : ℤ) * (n - 1)) • q ψ⁻¹ := by sorry
