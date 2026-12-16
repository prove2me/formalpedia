-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelProjection.trC_heq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:12:19.258043+00:00
-- url     : https://prove2.me/submissions/2af59fee-08eb-402d-abac-366284841154

import Definitions.hex_e0.hex_40.Def_Formalism_LocalToGlobal_InertKernelTheory_ProjRSurj
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelProjection
open Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Classical
open Formalism.BasicNotions Formalism.MainNotions.G.CmpJ Formalism.L2.G
variable {D : D7} {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
namespace Formalism.L2.KerInert.SecondKernelProjection
theorem _root_.solution {C C' : ColumnChain D.R D.what₂.Tau (D.hcW u)} (hC : C = C') (i : ℕ) (φ : C'.cls i → C'.Y i → ℂ)
    (ψ : C.cls i → C.Y i → ℂ) (hφ : HEq φ ψ) : trC hC i φ = ψ := by
  subst hC
  exact eq_of_heq hφ
end Formalism.L2.KerInert.SecondKernelProjection
