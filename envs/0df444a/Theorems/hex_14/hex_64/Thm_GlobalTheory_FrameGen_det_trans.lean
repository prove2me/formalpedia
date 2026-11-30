-- Prove2me | Theorems.hex_14.hex_64.Thm_GlobalTheory_FrameGen_det_trans
-- name    : GlobalTheory.FrameGen.det_trans
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:22:26.466191+00:00
-- url     : https://prove2.me/theorems/1464f026-3e96-5ae9-ab3d-e8cef51f6598
-- title:
--   Frame Gen: det trans
-- statement:
--   The Frame Gen construction uses the det trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGenOfFrames.lean#L316-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGenOfFrames.lean#L316-L332

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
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

theorem GlobalTheory.FrameGen.det_trans (hL : L.IsLB) {U U' : Z.Opens} {Y V : Scheme.{0}} {x : Y ⟶ Z} {v : V ⟶ Z} {n : ℕ}
    {b : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk U.ι))} {b' : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk U'.ι))}
    {f : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk x))} (hf : BasisAlong G L N (𝟙 _) f)
    {h : Over.mk v ⟶ Over.mk U.ι} {h' : Over.mk v ⟶ Over.mk U'.ι} {P : Matrix (Fin n) (Fin n) Γ(V, ⊤)}
    (hP : Rel G L N h b h' b' P) (c : Γ(V, ⊤)ˣ) (hc : c.val = P.det) (y : Y ⟶ V) (e : y ≫ v = x)
    {xU : Over.mk x ⟶ Over.mk U.ι} {xU' : Over.mk x ⟶ Over.mk U'.ι} {M M' : GL (Fin n) Γ(Y, ⊤)}
    (hM : Rel G L N xU b (𝟙 _) f M.val) (hM' : Rel G L N xU' b' (𝟙 _) f M'.val) {Y' : Scheme.{0}} (r : Y' ⟶ Y) (z : Y') :
    gm r z ⊤ (Matrix.GeneralLinearGroup.det M) = gm (r ≫ y) z ⊤ c * gm r z ⊤ (Matrix.GeneralLinearGroup.det M') := by sorry
