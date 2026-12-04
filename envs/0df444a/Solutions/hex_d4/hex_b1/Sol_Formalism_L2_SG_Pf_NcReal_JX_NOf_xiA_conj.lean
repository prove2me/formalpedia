-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.xiA_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:43:27.46485+00:00
-- url     : https://prove2.me/submissions/3c61e44c-510b-4f0d-9248-93ec10a09841

import Mathlib
import Definitions.hex_d1.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GpHerm
import Definitions.hex_4d.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibFibT
import Definitions.hex_b6.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_StarEqConj
import Theorems.hex_97.hex_36.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_star_eq_conj__c4393b6b8d6c
import Theorems.hex_8f.hex_49.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_theta_spec
import Theorems.hex_fe.hex_83.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_entry_rel
import Theorems.hex_dc.hex_68.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Gp_diag_star
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf
theorem _root_.solution {X0 : Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E} {xs : Fin D.R.rS → (VS D).V}
    {M : Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E} (hok : DataOK X X0 xs M) (a : Fin D.R.rS) :
    D.host.conj (xiA X0 xs M a) = -xiA X0 xs M a := by
  have hs : ∀ t : D.host.E, D.host.conj t = star t := fun t => (star_eq_conj' t).symm
  have hθ : D.host.conj (theta D) = 1 - theta D := eq_sub_of_add_eq' (theta_spec (D := D)).2
  have hM : star (M a a) = -Gp D X0 xs a a - M a a := eq_sub_of_add_eq' (entry_rel X hok a a)
  unfold xiA
  rw [map_add, map_mul, hθ, hs (M a a), hs (Gp D X0 xs a a), Gp_diag_star X0 xs a, hM]
  ring
end Formalism.L2.SG.Pf.NcReal.JX.NOf
