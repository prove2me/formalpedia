-- Prove2me | solution 1 for GlobalTheory.ThetaPtDet.conclusion_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:23:48.465062+00:00
-- url     : https://prove2.me/submissions/2d40a4eb-a4d3-4d31-a71f-e5f1c4da0b3e

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Theorems.hex_55.hex_b5.Thm_GlobalTheory_ThetaPtDet_act_natCast
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaPtDet
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaPtDet
theorem _root_.solution {S : Scheme.{0}} (P P' : PolAV S) (φ : P.A ≅ P'.A) (hφ : IsPolIso P P' φ)
    {O : Type} [Ring O] [StarRing O] (ρ : P.OAct O) (ρ' : P'.OAct O) (m : ℕ) :
    ρ.act (m : O) ≫ φ.hom = φ.hom ≫ ρ'.act (m : O) := by
  have := hφ.1
  rw [act_natCast ρ.toRingAct, act_natCast ρ'.toRingAct, MonObj.comp_pow, Category.comp_id]
  exact (map_pow (IsMonHom.monoidHom φ.hom P.A) _ m).trans (congrArg (· ^ m) (Category.id_comp φ.hom))
end GlobalTheory.ThetaPtDet
