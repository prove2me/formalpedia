-- Prove2me | solution 1 for Formalism.L2.Col.topNum_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:33:43.72731+00:00
-- url     : https://prove2.me/submissions/5eb4b672-1ce9-449d-a8ad-bebef6a162e2

import Definitions.hex_a0.hex_84.Def_Formalism_LocalToGlobal_Columns_XiTopTilRefHolds
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Theorems.hex_63.hex_e4.Thm_Formalism_L2_Col_xt_a_eq
import Theorems.hex_94.hex_41.Thm_Formalism_L2_Col_xt_cOf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace Formalism.L2.Col
theorem _root_.solution {m2 : ℕ} (hm : R.m = m2 + 2) : TopNum R (m2 + 1) where
  a_eq := by
    have h := xt_a_eq (R := R) hm
    have e : R.m - 1 = m2 + 1 + 1 - 1 := by omega
    rwa [e] at h
  a_le := by
    have h := xt_a_eq (R := R) hm
    have e : R.m - 1 = m2 + 1 + 1 - 1 := by omega
    rw [e] at h
    rw [h]
    unfold Ranks.N
    have e2 : (m2 + 1 + 1) * (R.t + 1) = (m2 + 1) * (R.t + 1) + (R.t + 1) := by ring
    omega
  c0 := xt_cOf hm
end Formalism.L2.Col
