-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.Ta_famOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:00:56.407772+00:00
-- url     : https://prove2.me/submissions/23a1f61b-6c07-4551-bc79-49aebcb68040

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_c4.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lE_eq
import Theorems.hex_b6.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sum_SOf
import Theorems.hex_7d.hex_5c.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauR_famOf
import Theorems.hex_cc.hex_44.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_sz_eq__056179ff5697

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
variable (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hτ : TauNat L) : (famOf L m A).Ta = ∑ w ∈ L.supp, SizeData₂.sz w (L.tau w) := by
  show 2 * ∑ z ∈ SOf L, LChain2.lE z * (famOf L m A).tauR z = _
  have h := sum_SOf L (fun w => SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) * L.tau w)
    (fun w hw => by rw [L.tau_supp w hw, mul_zero])
  rw [Finset.sum_congr rfl (fun z _ => by rw [lE_eq D z, tauR_famOf L m A hτ]), h, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun w _ => (sz_eq' w _).symm)
end Formalism.L2.GlobalTheoryTheory.FamRec
