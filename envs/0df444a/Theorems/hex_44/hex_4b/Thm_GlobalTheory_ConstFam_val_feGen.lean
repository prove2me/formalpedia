-- Prove2me | Theorems.hex_44.hex_4b.Thm_GlobalTheory_ConstFam_val_feGen
-- name    : GlobalTheory.ConstFam.val_feGen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T15:15:19.311111+00:00
-- url     : https://prove2.me/theorems/444b1871-6c22-4f80-85a5-ddcab5dd13a0
-- title:
--   Const Fam: val fe Gen
-- statement:
--   The Const Fam construction uses the val fe Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsFETranslateFeTranslate.lean#L159-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsFETranslateFeTranslate.lean#L159-L164

import Mathlib
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_9f.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdNeg
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_51.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGen
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_e4.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsFETranslateFeTranslate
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ConstFam
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange
variable {k : Type} [Field k] (D : DegPre k)

theorem GlobalTheory.ConstFam.val_feGen (j : ℕ) (mu α : D.X) {T : Over (Spec (CommRingCat.of k))} (ρ : T ⟶ D.P.A) (κ : T ⟶ TK k)
    {z : T.left} {J} (hJ : Good D.P.L z J) :
    val (feGen D j mu α) ρ.left z J =
      cubN (th D z J) j (cP D T α) (cP D T mu) ρ * (th D z J (cP D T α) ρ (cP D T mu))⁻¹ *
        (val (D.tau mu α) κ.left z J * (val (D.psi mu) κ.left z J ^ j * val D.rigK κ.left z J ^ j)) := by sorry
