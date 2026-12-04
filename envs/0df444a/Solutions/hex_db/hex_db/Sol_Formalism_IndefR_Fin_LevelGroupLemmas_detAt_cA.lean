-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.detAt_cA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:06:48.366114+00:00
-- url     : https://prove2.me/submissions/dd6d1fa3-7ed3-407c-a569-a25c242239d3

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_45.hex_e7.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_isIdem_cA
import Theorems.hex_09.hex_f7.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_detAt_val
import Theorems.hex_79.hex_64.Thm_Formalism_L2_Theta_det_conj_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {e : AE D} (he : e * e = e) (V : HSp D) (g : GA D V) :
    detAt (cA D e) V g = Units.map (cA D).toMonoidHom (detAt e V g⁻¹) := by
  apply Units.ext
  rw [detAt_val (isIdem_cA he)]
  show _ = cA D ((detAt e V g⁻¹ : (AE D)ˣ) : AE D)
  rw [detAt_val he, map_add, map_mul, map_sub, map_one]
  have h1 := det_conj_mul V g⁻¹
  have h2 : (mt V g).det * (mt V g⁻¹).det = 1 := by rw [← Matrix.det_mul, mtG_inv, Matrix.det_one]
  have h3 : cA D (mt V g⁻¹).det = (mt V g).det := by
    calc cA D (mt V g⁻¹).det = cA D (mt V g⁻¹).det * ((mt V g).det * (mt V g⁻¹).det) := by rw [h2, mul_one]
      _ = (mt V g).det * (cA D (mt V g⁻¹).det * (mt V g⁻¹).det) := by ring
      _ = (mt V g).det := by rw [h1, mul_one]
  rw [h3]
end Formalism.IndefR.Fin.LevelGroupLemmas
