-- Prove2me | Theorems.hex_14.hex_ef.Thm_GlobalTheory_RigTriv_normalize
-- name    : GlobalTheory.RigTriv.normalize
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:27:20.601185+00:00
-- url     : https://prove2.me/theorems/14ef30a7-6924-5c9d-894c-32c3c13a5983
-- title:
--   Rig Triv: normalize
-- statement:
--   The Rig Triv construction uses the normalize property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorRigidifiedLocallyTrivial.lean#L39-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorRigidifiedLocallyTrivial.lean#L39-L59

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorRigidifiedLocallyTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.RigTriv
variable {T X : Scheme.{0}}

theorem GlobalTheory.RigTriv.normalize (p : X ⟶ T) (e : T ⟶ X) {N : LB X} (hN : N.IsLB)
    (t : LB.Gen (N.pull e)) (ht : t.IsGen) (W : X.Opens) (hW : ∀ x ∈ W, e (p x) ∈ W)
    (s : LB.Gen (N.pull W.ι)) (hs : s.IsGen) :
    ∃ n : LB.Gen (LB.LinComb N (fun _ : PUnit => W.ι ≫ 𝟙 X) (fun _ => 1)), n.IsGen ∧
      ∀ (Z : Scheme.{0}) (m : Z ⟶ W.toScheme) (z : Z) (J), Good N z J →
        m ≫ W.ι ≫ p ≫ e = m ≫ W.ι → val n m z J = val t (m ≫ W.ι ≫ p) z J := by sorry
