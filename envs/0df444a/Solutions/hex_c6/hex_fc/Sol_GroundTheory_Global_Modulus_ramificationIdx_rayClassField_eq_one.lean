-- Prove2me | solution 1 for GroundTheory.Global.Modulus.ramificationIdx_rayClassField_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:23.645219+00:00
-- url     : https://prove2.me/submissions/f0077e9e-a5a0-434c-a915-4ee22c120776

import Mathlib
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_17.hex_77.Def_GroundTheory_GlobalFields_ClassFieldConsequences_IdealRayClass
import Definitions.hex_a4.hex_3d.Def_GroundTheory_GlobalFields_ClassFieldConsequences_OpenSubgroup
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_9b.hex_88.Def_GroundTheory_GlobalFields_GlobalArtinMap_ArtinMap
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Theorems.hex_c6.hex_d3.Thm_GroundTheory_Global_Modulus_unitFiltrationUnits_le_ker_localSymbol
import Theorems.hex_52.hex_56.Thm_GroundTheory_Global_ramificationIdx_eq_one_of_units_le_ker_localSymbol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal WithZero
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped Pointwise
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]
open GroundTheory.Global.Modulus
variable (𝔪 : Modulus K)
variable (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
namespace GroundTheory.Global.Modulus
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ 𝔪.ideal)
    (w : HeightOneSpectrum (𝓞 (𝔪.rayClassField Ω))) [w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
  ramificationIdx_eq_one_of_units_le_ker_localSymbol v (𝔪.unitFiltrationUnits_le_ker_localSymbol Ω hv) w
end GroundTheory.Global.Modulus
