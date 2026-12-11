-- Prove2me | Theorems.hex_3a.hex_b3.Thm_GlobalTheory_CechInv_cocycle_at
-- name    : GlobalTheory.CechInv.cocycle_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-11T05:24:15.142809+00:00
-- url     : https://prove2.me/theorems/3ab3878d-d6a3-525a-b76a-600cb379c844
-- title:
--   Cech Inv: cocycle at
-- statement:
--   The Cech Inv construction uses the cocycle at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivativeCechCocycleInvariantVectorFieldIsCobou.lean#L164-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivativeCechCocycleInvariantVectorFieldIsCobou.lean#L164-L170

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCechCocycleInvariantVectorFieldIsCobou
import Theorems.hex_09.hex_92.Thm_GlobalTheory_FormalCocycle_cocycle_at
import Theorems.hex_67.hex_65.Thm_GlobalTheory_SecAff_cocycle_at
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

theorem GlobalTheory.CechInv.cocycle_at {V : J → A.left.Opens} {φ : ∀ a b, Γ(A.left, V a ⊓ V b)}
    (hφ : ∀ (a b c : J) (P : GPt A), P.In (V a) → P.In (V b) → P.In (V c) →
      valR P.x _ (φ a b) + valR P.x _ (φ b c) = valR P.x _ (φ a c))
    {C : Type} [CommRing C] (x : Sp C ⟶ A.left) {a b c : J} (ha : ⊤ ≤ x ⁻¹ᵁ V a) (hb : ⊤ ≤ x ⁻¹ᵁ V b)
    (hc : ⊤ ≤ x ⁻¹ᵁ V c) : valR x _ (φ a b) + valR x _ (φ b c) = valR x _ (φ a c) := by sorry
