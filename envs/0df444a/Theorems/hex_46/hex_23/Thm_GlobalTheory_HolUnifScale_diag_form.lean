-- Prove2me | Theorems.hex_46.hex_23.Thm_GlobalTheory_HolUnifScale_diag_form
-- name    : GlobalTheory.HolUnifScale.diag_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:06:08.516352+00:00
-- url     : https://prove2.me/theorems/46236e58-4115-5a82-808e-4663fb7dafdb
-- title:
--   Hol Unif Scale: diag form
-- statement:
--   The Hol Unif Scale construction uses the diag form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RescaledUniformization.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RescaledUniformization.lean#L70-L77

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_b8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescaledUniformization
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f6.hex_8c.Thm_GlobalTheory_CubeLift_Reduces_scale
import Theorems.hex_59.hex_1a.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_scale
import Theorems.hex_80.hex_94.Thm_GlobalTheory_KeyRoot_IsValAt_scale
import Theorems.hex_78.hex_61.Thm_GlobalTheory_KeyRoot_IsVal_scale
import Theorems.hex_a1.hex_d4.Thm_GlobalTheory_RigidGeneric_Pulls_scale
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_ZM_SegreCoord_scale
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (defCoord polydisc)
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.HolUnifScale
variable {g : ℕ} {A : Over (Sp ℂ)} [GrpObj A] {Lb : LB A.left}

theorem GlobalTheory.HolUnifScale.diag_form (lam : Fin g → ℂ) (h : ∀ j, lam j ≠ 0) (d : Fin g → ℝ) (z l : Fin g → ℂ) :
    z ⬝ᵥ (Matrix.diagonal fun j ↦ ((d j * ‖lam j‖ ^ 2 : ℝ) : ℂ)).mulVec (star l) =
      scale lam h z ⬝ᵥ (Matrix.diagonal fun j ↦ (d j : ℂ)).mulVec (star (scale lam h l)) := by sorry
