-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.existsUnique_formalGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:39:46.728114+00:00
-- url     : https://prove2.me/submissions/48266ef2-dcab-491f-b30d-b56f1d4df7ed

import Mathlib
import Definitions.hex_32.hex_9e.Def_GroundTheory_LocalFields_FormalGroups_LubinTate
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Theorems.hex_70.hex_7c.Thm_GroundTheory_LocalField_FormalGroup_eq_lubinTateFormalGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (IsLocalRing.ResidueField A)] {π : A} {f g h : PowerSeries A}
variable (hπ : Irreducible π)
include hπ
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hf : IsLubinTateSeries π f) :
    ∃! F : FormalGroup A, ∃ φ : Hom F F, φ.toPowerSeries = f :=
  ⟨lubinTateFormalGroup hπ hf, ⟨lubinTateEndo hπ hf, rfl⟩,
    fun F ⟨φ, hφ⟩ => eq_lubinTateFormalGroup hπ hf F φ hφ⟩
end GroundTheory.LocalField.FormalGroup
