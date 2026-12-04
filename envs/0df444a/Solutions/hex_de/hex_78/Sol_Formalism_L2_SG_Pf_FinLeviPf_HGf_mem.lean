-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinLeviPf.HGf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:54:30.523956+00:00
-- url     : https://prove2.me/submissions/3654d30d-ca26-4341-879e-673304da8d29

import Mathlib
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_b3.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_FinLevi
import Theorems.hex_dd.hex_f4.Thm_Formalism_L2_SG_Pf_FinLeviPf_Hm_e
import Theorems.hex_0e.hex_16.Thm_Formalism_L2_SG_Pf_FinLeviPf_Hm_f
import Theorems.hex_f7.hex_08.Thm_Formalism_L2_SG_Pf_FinLeviPf_levi_fixes_z
import Theorems.hex_6c.hex_d5.Thm_Formalism_L2_SG_Pf_FinLeviPf_HGf_fmat
import Theorems.hex_cd.hex_51.Thm_Formalism_L2_SG_Pf_Level_Hm_e
import Theorems.hex_6c.hex_48.Thm_Formalism_L2_SG_Pf_Level_Hm_f
import Theorems.hex_44.hex_dc.Thm_Formalism_L2_SG_Pf_Level_levi_fixes_z


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open scoped TensorProduct
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinLeviPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word}
variable {G G' : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)}
namespace Formalism.L2.SG.Pf.FinLeviPf
theorem _root_.solution (h : SA (u := u) G G') (h' : SA (u := u) G' G) : HGf h h' ∈ Hfin X u := by
  intro x hx
  rw [HGf_fmat]
  rcases hx with (⟨a, rfl⟩ | ⟨a, rfl⟩) | hz
  · exact Hm_e a
  · exact Hm_f a
  · rw [Set.mem_singleton_iff] at hz; rw [hz]; exact levi_fixes_z
end Formalism.L2.SG.Pf.FinLeviPf
