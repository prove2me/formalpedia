-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.lubinTateHom_self_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:14:31.705644+00:00
-- url     : https://prove2.me/submissions/936b8a26-cc22-4202-9f98-305171f65191

import Mathlib
import Definitions.hex_32.hex_9e.Def_GroundTheory_LocalFields_FormalGroups_LubinTate
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup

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
  [Finite (IsLocalRing.ResidueField A)] {π : A} (hπ : Irreducible π) {f g h : PowerSeries A}
include hπ
variable (hf : IsLubinTateSeries π f) (hg : IsLubinTateSeries π g) (hh : IsLubinTateSeries π h)
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution :
    (lubinTateHom hπ hf hf π).toPowerSeries = f :=
  (eq_lubinTateHom_toPowerSeries hπ hf hf π hf.constantCoeff_eq_zero hf.coeff_one rfl).symm
end GroundTheory.LocalField.FormalGroup
