-- Prove2me | Theorems.hex_06.hex_db.Thm_P2M_GlobalTheory_TorusRM_LamAdd_lamUnif___9cce9a423f39
-- name    : P2M_GlobalTheory_TorusRM_LamAdd_lamUnif___9cce9a423f39
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:36:43.592484+00:00
-- url     : https://prove2.me/theorems/06dbe333-a259-5126-a492-09e9ac32c18f
-- title:
--   P2 M Global Theory Torus RM Lam Add lam Unif   9cce9a423f39: P2 M Global Theory Torus RM Lam Add lam Unif   9cce9a423f39
-- statement:
--   The P2 M Global Theory Torus RM Lam Add lam Unif   9cce9a423f39 construction uses the P2 M Global Theory Torus RM Lam Add lam Unif   9cce9a423f39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormsAddOfFactorProduct.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormsAddOfFactorProduct.lean#L87-L88

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishingBundleGenerated
import Definitions.hex_85.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianUniformization
import Definitions.hex_fa.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DifferentiableOnProdOfForall
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfSameFactor
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFactorAHLamDiag
import Definitions.hex_50.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormsAddOfFactorProduct
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusRM GlobalTheory.TorusRM.LamAdd
open GlobalTheory.ProdUnifSq
variable {A : Over (Sp ℂ)} [GrpObj A] {g : ℕ}

theorem P2M_GlobalTheory_TorusRM_LamAdd_lamUnif___9cce9a423f39 [IsCommMonObj A] {L L₁ : LB A.left} (u₁ : HolUnif A L₁ g) (u : HolUnif A L g) (hex : u.ex = u₁.ex) :
    (lamUnif u₁ u hex).Λ = sqLat u₁.Λ := by sorry

alias «GlobalTheory».«TorusRM».«LamAdd».«lamUnif_Λ» := P2M_GlobalTheory_TorusRM_LamAdd_lamUnif___9cce9a423f39
