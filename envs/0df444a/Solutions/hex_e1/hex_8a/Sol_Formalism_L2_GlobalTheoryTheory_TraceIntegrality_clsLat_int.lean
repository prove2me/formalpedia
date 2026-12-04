-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.clsLat_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:15:48.4013+00:00
-- url     : https://prove2.me/submissions/0b17ee6d-6645-4135-b794-854c021ab092

import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieInt
import Theorems.hex_db.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ClassTie_lat_int
import Theorems.hex_82.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ColLevel_lat_int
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
open NumberField Formalism.UG IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {D : D7} (X : Formalism.L2.Herm.FullTied D) (u : D.what₂.Word) (i : ℕ) (hi : i ≤ D.R.m)
    (c : (D.mem u).C.cls i) :
    ∀ x ∈ D.clsLat u i c, x ∈ Formalism.MainNotions.flipTwoThree.dualSub (D.sp.X i) (D.clsLat u i c) := by
  intro x hx y hy
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · exact ColLevel.lat_int (X.base.lev0 u) c hy hx
  · exact ClassTie.lat_int (X.base.cls u i h1 hi) (X.base.lev u i h1 hi).Lb_int c hy hx
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
