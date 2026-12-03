-- Prove2me | Theorems.hex_36.hex_e8.Thm_GlobalTheory_SharpShape_label_iff
-- name    : GlobalTheory.SharpShape.label_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:15:08.369525+00:00
-- url     : https://prove2.me/theorems/36e82ae2-f7a7-51fa-b4c3-e6982c810569
-- title:
--   Sharp Shape: label iff
-- statement:
--   The Sharp Shape construction uses the label iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EighthPowerShapeDependsOnlyOnMatrices.lean#L244-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EighthPowerShapeDependsOnlyOnMatrices.lean#L244-L273

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxesStatement
import Definitions.hex_eb.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitutionStatement
import Definitions.hex_38.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDefStatement
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_94.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOfIsMinInClassTwoOfSameClassFour
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_ea.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerShapeDependsOnlyOnMatrices
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SharpShape
open GlobalTheory.CechPic GlobalTheory.ClassMin
variable {h g k : ℕ} {o : Type} [CommRing o] {b : TBase o k} {J : Type} {S : Scheme.{0}} {s : S ⟶ Sp o}

theorem GlobalTheory.SharpShape.label_iff (c : SiegPre h k (b.ζ : o) s) (t : TObj g k J b s) (pr : Fin 8 → (t.A ⟶ c.A))
    (hpr : ∀ u, IsMonHom (pr u))
    (hprod : ∀ (T : Over S) (y : Fin 8 → (T ⟶ c.A)), ∃! x : T ⟶ t.A, ∀ u, x ≫ pr u = y u)
    (a : Matrix (Fin 8) (Fin 8) ℤ) (F : t.A ⟶ t.A) (hF : ∀ u, F ≫ pr u = (List.ofFn fun v => pr v ^ a u v).prod)
    (e : Fin (2 * g) → Fin 8 → (Fin h ⊕ Fin h → ℤ)) (he : ∀ i u, (t.pt i ≫ pr u).left = (c.lev (e i u)).left)
    (i : Fin (2 * g)) (m : Ix g k) :
    t.pt i ≫ F = t.lab m ↔ ∀ u, levHom c (Out.baseOver S) (Multiplicative.ofAdd
      (∑ v, a u v • e i v - ∑ i', ((m i').val : ℤ) • e i' u)) = 1 := by sorry
