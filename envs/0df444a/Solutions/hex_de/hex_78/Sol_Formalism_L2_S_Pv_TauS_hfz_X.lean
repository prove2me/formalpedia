-- Prove2me | solution 1 for Formalism.L2.S.Pv.TauS.hfz_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:06:34.774779+00:00
-- url     : https://prove2.me/submissions/b75ee990-844f-4a9f-9bcc-5f8bef38d305

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
import Theorems.hex_6f.hex_35.Thm_Formalism_L2_SG_PoincareInHH_Cut_hform_crd
import Theorems.hex_de.hex_bc.Thm_Formalism_L2_SG_PoincareInHH_Cut_phi_hform


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.TauS
open Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.S.Pv.TauS
theorem _root_.solution (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) (a : Fin D.R.rS) :
    hJ (X.B.I.ε v) (rv X.B.I v (X.fR a)) (rv X.B.I v (X.zR u)) = 0 := by
  rw [← Formalism.L2.SG.PoincareInHH.Cut.phi_hform]
  have h0 : Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J (X.fR a) (X.zR u) = 0 := by
    apply X.ιE.injective
    rw [map_zero]
    exact (Formalism.L2.SG.PoincareInHH.Cut.hform_crd (X := X) (X.fY a) (X.zu u)).trans (X.zu_orth u a).2
  rw [h0, map_zero]
end Formalism.L2.S.Pv.TauS
