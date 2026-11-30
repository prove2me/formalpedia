-- Prove2me | Theorems.hex_45.hex_ca.Thm_GlobalTheory_ZH_FrameNorm_torsFrame_val
-- name    : GlobalTheory.ZH.FrameNorm.torsFrame_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:25:36.084237+00:00
-- url     : https://prove2.me/theorems/45ca60b8-6c33-5557-a1f9-ac3232cad44a
-- title:
--   Frame Norm: tors Frame val
-- statement:
--   The Frame Norm construction uses the tors Frame val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPosIsGreatestNormMulVecOnKer.lean#L101-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPosIsGreatestNormMulVecOnKer.lean#L101-L145

import Mathlib
import Definitions.hex_0c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValUnitNeZero
import Definitions.hex_b3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitWeightZeroIntegralCoordsStatement
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormConstSec
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fe.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPosIsGreatestNormMulVecOnKer
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory.ZH.FrameNorm
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FrameNorm
open CrdCalc
variable {C : Type} [Field C] {X Y : Scheme.{0}}
variable {S : Scheme.{0}} (P : PolAV S) (rig : LB.Gen (P.L.pull (eSec P.A))) (y : Sp C ⟶ S)

theorem GlobalTheory.ZH.FrameNorm.torsFrame_val {n : ℕ} {a : baseOver S ⟶ P.A} {τ} (h : IsTorsFrame P rig n a τ) :
    ∃ α : LB.Gen (LB.LinComb P.L (K := Fin 2) ![𝟙 P.A.left, (𝟙 P.A ^ n).left] ![(n : ℤ) ^ 2, -1]), α.IsGen ∧
      (∀ m, ⊤ ≤ (y ≫ eSec P.A) ⁻¹ᵁ P.L.U m →
        valR (y ≫ eSec P.A) (LB.wchart P.L ![𝟙 P.A.left, (𝟙 P.A ^ n).left] fun _ => m) (α.s fun _ => m).val =
          rigVal P rig y m ^ n ^ 2 * (rigVal P rig y m)⁻¹) ∧
      ∃ m : Fin 2 → P.L.ι, ⊤ ≤ (y ≫ a.left) ⁻¹ᵁ P.L.U (m 0) ∧ ⊤ ≤ (y ≫ eSec P.A) ⁻¹ᵁ P.L.U (m 1) ∧
        valR y (LB.wchart P.L (fun _ : Fin 1 => a.left) fun _ => m 0) (τ.s fun _ => m 0).val ^ n ^ 2 =
          valR (y ≫ a.left) (LB.wchart P.L ![𝟙 P.A.left, (𝟙 P.A ^ n).left] m) (α.s m).val *
            rigVal P rig y (m 1) := by sorry
