-- Prove2me | solution 1 for Formalism.IndefR.Eqv.Act.levFn_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:01.428362+00:00
-- url     : https://prove2.me/submissions/8b13027d-6744-4ecf-ad7b-1fa4111a5822

import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_8d.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqAct
import Theorems.hex_4c.hex_5b.Thm_Formalism_IndefR_Eqv_Act_levFn_flag_one
import Theorems.hex_4e.hex_26.Thm_Formalism_IndefR_Lev_levFn_flag_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank}
namespace Formalism.IndefR.Eqv.Act
theorem _root_.solution {x y : GL (Fin V.rank) (EAf D)} (hx : x ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β L)
    (hy : y ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β L) :
    Formalism.L2.DIV.levFn β (flagL L) (x⁻¹ * y * x) = Formalism.L2.DIV.levFn β (flagL L) y := by
  have hxi : x⁻¹ ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β L := Subgroup.inv_mem _ hx
  have hxy : x⁻¹ * y ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β L := Subgroup.mul_mem _ hxi hy
  rw [levFn_flag_mul hxy hx, levFn_flag_mul hxi hy]
  have e : Formalism.L2.DIV.levFn β (flagL L) x⁻¹ * Formalism.L2.DIV.levFn β (flagL L) x = 1 := by
    rw [← levFn_flag_mul hxi hx, inv_mul_cancel, levFn_flag_one]
  calc Formalism.L2.DIV.levFn β (flagL L) x⁻¹ * Formalism.L2.DIV.levFn β (flagL L) y * Formalism.L2.DIV.levFn β (flagL L) x
      = Formalism.L2.DIV.levFn β (flagL L) y * (Formalism.L2.DIV.levFn β (flagL L) x⁻¹ * Formalism.L2.DIV.levFn β (flagL L) x) := by
        rw [mul_comm (Formalism.L2.DIV.levFn β (flagL L) x⁻¹), mul_assoc]
    _ = Formalism.L2.DIV.levFn β (flagL L) y := by rw [e, mul_one]
end Formalism.IndefR.Eqv.Act
