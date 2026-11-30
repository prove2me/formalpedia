-- Prove2me | Theorems.hex_20.hex_4c.Thm_GlobalTheory_ZH_TorsFrame_frame_val
-- name    : GlobalTheory.ZH.TorsFrame.frame_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:29:57.537714+00:00
-- url     : https://prove2.me/theorems/204c1197-3563-41a5-991a-7311a73304cb
-- title:
--   Tors Frame: frame val
-- statement:
--   The Tors Frame construction uses the frame val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionFrameIsUnitAlongSection.lean#L96-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionFrameIsUnitAlongSection.lean#L96-L167

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrameUnit
import Definitions.hex_02.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFrameIsUnitAlongSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorsFrame
open GlobalTheory.Points

theorem GlobalTheory.ZH.TorsFrame.frame_val {B : Scheme.{0}} (P : PolAV B) (rig : LB.Gen (P.L.pull (eSec P.A))) (n : ℕ)
    (x : baseOver B ⟶ P.A) (hx : x ^ n = 1)
    (τ : LB.Gen (LB.LinComb P.L (Y := (baseOver B).left) (K := Fin 1) (fun _ => x.left) (fun _ => 1)))
    (α : LB.Gen (LB.LinComb P.L (K := Fin 2) ![𝟙 P.A.left, (mulA P.A n).left] ![(n : ℤ) ^ 2, -1]))
    (hc : LB.Gen.Corr P.L _ _ _ _ (powFrame P.A P.L x τ ((n : ℤ) ^ 2))
        (LB.mulGen P.L _ _ _ _ (LB.pullGen P.L _ _ α x.left) (rigT P.A P.L rig (baseOver B) 1)))
    {K : Type} [Field K] (y : Sp K ⟶ B) (jP : P.L.ι) (hj : Set.range (y ≫ x.left) ⊆ P.L.U jP) :
    ∃ jP', Set.range (y ≫ eSec P.A) ⊆ P.L.U jP' ∧
      valF (X := (baseOver B).left) y _ (τ.s fun _ => jP).val ^ (n ^ 2) =
        valF (y ≫ x.left) _ (α.s ![jP, jP']).val * valF y _ (rig.s fun _ => jP').val := by sorry
