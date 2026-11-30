-- Prove2me | solution 1 for Formalism.L2.SG.LocVol.tCongX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:52:40.461969+00:00
-- url     : https://prove2.me/submissions/43ec071b-453e-43fb-8d6a-43d5c4e512b9

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Theorems.hex_89.hex_bf.Thm_Formalism_L2_SG_LocVol_T_sub_one_dvd
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVol
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct Classical
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
namespace Formalism.L2.SG.LocVol
theorem _root_.solution : TCongX X u u' := by
  intro p
  have hg : (gAt X p.1 : ℤ) ∣ ((D.host.QS * D.host.q * D.host.d * (D.host.g 0 * D.host.g 1) ^ 2 : ℕ) : ℤ) := by
    apply Int.natCast_dvd_natCast.mpr
    apply Dvd.dvd.mul_left
    unfold gAt
    split_ifs
    · exact dvd_pow (dvd_mul_right _ _) two_ne_zero
    · exact dvd_pow (dvd_mul_left _ _) two_ne_zero
  have h := dvd_sub (hg.trans (T_sub_one_dvd D u)) (hg.trans (T_sub_one_dvd D u'))
  have e : (((D.mem u).A.T : ℕ) : ℤ) - 1 - ((((D.mem u').A.T : ℕ) : ℤ) - 1) = (Tw u : ℤ) - Tw u' := by
    unfold Tw; ring
  rwa [e] at h
end Formalism.L2.SG.LocVol
