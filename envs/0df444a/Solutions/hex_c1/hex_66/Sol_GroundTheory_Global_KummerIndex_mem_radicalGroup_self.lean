-- Prove2me | solution 1 for GroundTheory.Global.KummerIndex.mem_radicalGroup_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:59:27.861162+00:00
-- url     : https://prove2.me/submissions/57a87bdb-83c2-4e9b-ba32-595ee191e640

import Mathlib
import Definitions.hex_f4.hex_f0.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_HasEnoughRootsOfUnityOfRingHom
import Definitions.hex_de.hex_22.Def_GroundTheory_GlobalFields_KummerTheory_SplittingKummer
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_ec.hex_32.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNorms
import Definitions.hex_79.hex_56.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh Module
  Filter IntermediateField AdeleBaseChange
open GroundTheory.Global.KummerIndex
variable (K : Type*) [Field K] (p : ℕ)
variable {K p}
namespace GroundTheory.Global.KummerIndex
theorem _root_.solution (y : Kˣ) : y ∈ radicalGroup K p y :=
  le_sup_left (a := Subgroup.zpowers y) (Subgroup.mem_zpowers y)
end GroundTheory.Global.KummerIndex
