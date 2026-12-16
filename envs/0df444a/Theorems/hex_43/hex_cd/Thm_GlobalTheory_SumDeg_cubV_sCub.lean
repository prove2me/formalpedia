-- Prove2me | Theorems.hex_43.hex_cd.Thm_GlobalTheory_SumDeg_cubV_sCub
-- name    : GlobalTheory.SumDeg.cubV_sCub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:19:22.498486+00:00
-- url     : https://prove2.me/theorems/43cd169e-96fe-5e09-b53f-e90d1519ca11
-- title:
--   Sum Deg: cub V s Cub
-- statement:
--   The Sum Deg construction uses the cub V s Cub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsProductDegenerationDataSum.lean#L351-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsProductDegenerationDataSum.lean#L351-L366

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_e3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianSchemeStatement
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiInOfComponent
import Definitions.hex_20.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductDegenerationDataSum
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumProd
open GlobalTheory GlobalTheory.SumDeg
variable {R : Type} [CommRing R] [IsDomain R] (D₁ D₂ : DegPre R) (P : PolAV (Spec (CommRingCat.of R)))
  (a₁ : P.A ⟶ D₁.P.A) (a₂ : P.A ⟶ D₂.P.A) [IsMonHom a₁] [IsMonHom a₂]

theorem GlobalTheory.SumDeg.cubV_sCub (hL : (sL D₁ D₂ P a₁ a₂).IsLB) {T : Over (Spec (CommRingCat.of R))} {z : T.left} {J}
    (hJ : Good (sL D₁ D₂ P a₁ a₂) z J) {J₁} (hJ₁ : Good D₁.P.L z J₁) {J₂} (hJ₂ : Good D₂.P.L z J₂)
    (x x' y : T ⟶ P.A) (h : (T.left ⟶ P.A.left) → (T.left.presheaf.stalk z)ˣ)
    (hh : h = chg₂ D₁.P.L D₂.P.L a₁.left a₂.left z J J₁ J₂) :
    cubV (sCub D₁ D₂ P a₁ a₂ hL) z J x x' y =
      h (x * x' * y).left * (h (x * x').left)⁻¹ * (h (x * y).left)⁻¹ * (h (x' * y).left)⁻¹ * h x.left * h x'.left *
        h y.left * (h (1 : T ⟶ P.A).left)⁻¹ *
      (cubV D₁.cub z J₁ (x ≫ a₁) (x' ≫ a₁) (y ≫ a₁) * cubV D₂.cub z J₂ (x ≫ a₂) (x' ≫ a₂) (y ≫ a₂)) := by sorry
