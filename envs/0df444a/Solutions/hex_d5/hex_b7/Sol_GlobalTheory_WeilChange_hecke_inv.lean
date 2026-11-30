-- Prove2me | solution 1 for GlobalTheory.WeilChange.hecke_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:08:53.624776+00:00
-- url     : https://prove2.me/submissions/48ab25a4-d152-4ab7-9061-d33cd6aaee43

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_c8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryAdelicCharOfHeckeChar
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_a0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTwistHeckeCharacters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.WeilChange
variable {D : D7}
namespace GlobalTheory.WeilChange
theorem _root_.solution {ν : (AE D)ˣ →* Circle} (hν : IsHeckeChar D ν) : IsHeckeChar D ν⁻¹ :=
  ⟨hν.1.inv, fun x => by rw [MonoidHom.inv_apply, hν.2, inv_one]⟩
end GlobalTheory.WeilChange
