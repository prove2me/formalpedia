-- Prove2me | Theorems.hex_0c.hex_55.Thm_GlobalTheory_FrameGen_TraitBasis_unique
-- name    : GlobalTheory.FrameGen.TraitBasis.unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:35:45.136521+00:00
-- url     : https://prove2.me/theorems/0c55c133-cd37-5e6b-a230-44c3fe087239
-- title:
--   Trait Basis: unique
-- statement:
--   The Trait Basis construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGenOfFrames.lean#L198-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGenOfFrames.lean#L198-L206

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FrameGen
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ)
variable {G L N}
variable {U : Z.Opens} {m n : ℕ} {b : Fin m → LB.Sec (LPow G L (N : ℤ) (Over.mk U.ι))}

theorem GlobalTheory.FrameGen.TraitBasis.unique (hL : L.IsLB) (hb : TraitBasis G L N U b) {F : Type} [Field F] [CharZero F] {w : Sp F ⟶ Z}
    (hw : Set.range w ⊆ abLocus G) {y : Over.mk w ⟶ Over.mk U.ι} {T₁ : Over Z} {h₁ : Over.mk w ⟶ T₁}
    {a : Fin n → LB.Sec (LPow G L (N : ℤ) T₁)} {M M'} (H : Rel G L N h₁ a y b M) (H' : Rel G L N h₁ a y b M') :
    M = M' := by sorry
