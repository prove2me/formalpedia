-- Prove2me | solution 1 for GlobalTheory.AbLaw.lbSheaf.exists_iso_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:37:53.379674+00:00
-- url     : https://prove2.me/submissions/9045776d-0d14-4e29-94c6-82d98d5d62e7

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Theorems.hex_18.hex_99.Thm_GlobalTheory_LB_exists_toMod_iso_of_restrict_iso
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
open GlobalTheory.AbLaw.lbSheaf
variable {M M' : LB X} {V W : X.Opens}
namespace GlobalTheory.AbLaw.lbSheaf
theorem _root_.solution (F : X.Modules) :
    (∃ M : LB X, M.IsLB ∧ Nonempty (lbSheaf M ≅ F)) ↔
      ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U), Nonempty (unitMod U.toScheme ≅ F.restrict U.ι) := by
  refine ⟨?_, exists_toMod_iso_of_restrict_iso F⟩
  rintro ⟨M, hM, ⟨φ⟩⟩ x
  obtain ⟨U, hx, ⟨e⟩⟩ := exists_restrict_iso hM x
  exact ⟨U, hx, ⟨e ≪≫ (Scheme.Modules.restrictFunctor U.ι).mapIso φ⟩⟩
end GlobalTheory.AbLaw.lbSheaf
