-- Prove2me | Theorems.hex_29.hex_ec.Thm_GlobalTheory_CechInv_valR_pairCocycle
-- name    : GlobalTheory.CechInv.valR_pairCocycle
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T05:07:46.508715+00:00
-- url     : https://prove2.me/theorems/29ecbb09-e057-5df3-9b2a-187890075d2b
-- title:
--   Cech Inv: val R pair Cocycle
-- statement:
--   The Cech Inv construction uses the val R pair Cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivativeCechCocycleInvariantVectorFieldIsCobou.lean#L174-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivativeCechCocycleInvariantVectorFieldIsCobou.lean#L174-L179

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCechCocycleInvariantVectorFieldIsCobou
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechInv
variable {K : Type} [Field K] {A : Over (Sp K)} {J : Type}
variable [GrpObj A]

theorem GlobalTheory.CechInv.valR_pairCocycle (V : J → A.left.Opens) (φ : ∀ a b, Γ(A.left, V a ⊓ V b)) (t t' : J × J × J)
    {C : Type} [CommRing C] (z : Sp C ⟶ (A ⊗ A).left) (hz : ⊤ ≤ z ⁻¹ᵁ (pairOpen V t ⊓ pairOpen V t')) :
    valR z _ (pairCocycle V φ t t') = valR (z ≫ μ[A].left) _ (φ t.1 t'.1) -
      valR (z ≫ (fst A A).left) _ (φ t.2.1 t'.2.1) - valR (z ≫ (snd A A).left) _ (φ t.2.2 t'.2.2) := by sorry
