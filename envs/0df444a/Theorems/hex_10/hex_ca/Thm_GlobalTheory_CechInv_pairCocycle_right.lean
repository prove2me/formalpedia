-- Prove2me | Theorems.hex_10.hex_ca.Thm_GlobalTheory_CechInv_pairCocycle_right
-- name    : GlobalTheory.CechInv.pairCocycle_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T06:00:56.54071+00:00
-- url     : https://prove2.me/theorems/10ca2af5-b3a4-5b5b-a338-fc9905be0ae1
-- title:
--   Cech Inv: pair Cocycle right
-- statement:
--   The Cech Inv construction uses the pair Cocycle right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivativeCechCocycleInvariantVectorFieldIsCobou.lean#L255-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivativeCechCocycleInvariantVectorFieldIsCobou.lean#L255-L282

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCechCocycleInvariantVectorFieldIsCobou
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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

theorem GlobalTheory.CechInv.pairCocycle_right (V : J → A.left.Opens) (φ : ∀ a b, Γ(A.left, V a ⊓ V b))
    (hφ : ∀ (a b c : J) (P : GPt A), P.In (V a) → P.In (V b) → P.In (V c) →
      valR P.x _ (φ a b) + valR P.x _ (φ b c) = valR P.x _ (φ a c))
    (e : A.left ⟶ A.left) (c₀ : J) (he : ⊤ ≤ e ⁻¹ᵁ V c₀) (i : A.left ⟶ (A ⊗ A).left)
    (i1 : i ≫ μ[A].left = 𝟙 _) (i2 : i ≫ (fst A A).left = e) (i3 : i ≫ (snd A A).left = 𝟙 _) :
    ∃ ψ : ∀ t : J × J × J, Γ(A.left, i ⁻¹ᵁ pairOpen V t), ∀ t t',
      (i.app (pairOpen V t ⊓ pairOpen V t')).hom (pairCocycle V φ t t') =
        (A.left.presheaf.map (homOfLE (show i ⁻¹ᵁ (pairOpen V t ⊓ pairOpen V t') ≤ i ⁻¹ᵁ pairOpen V t from
          fun _ h => h.1)).op).hom (ψ t) -
        (A.left.presheaf.map (homOfLE (show i ⁻¹ᵁ (pairOpen V t ⊓ pairOpen V t') ≤ i ⁻¹ᵁ pairOpen V t' from
          fun _ h => h.2)).op).hom (ψ t') := by sorry
