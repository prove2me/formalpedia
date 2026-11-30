-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.SPtrue_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:51:25.719473+00:00
-- url     : https://prove2.me/submissions/adc54d23-6919-4bcd-8cff-59bde55951ec

import Definitions.hex_42.hex_d0.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SymbolRealisableBound
import Definitions.hex_7f.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EvensBeforePairwise
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Definitions.hex_7a.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPtrueHom
import Theorems.hex_83.hex_de.Thm_Formalism_MainNotions_Pf14_pol_prod
import Theorems.hex_55.hex_57.Thm_Formalism_MainNotions_Pf14_Del_hom
import Theorems.hex_0b.hex_10.Thm_Formalism_MainNotions_Pf14_Dtop_hom
import Theorems.hex_bb.hex_63.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_pol_mul
import Theorems.hex_f4.hex_aa.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_pol_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable (p n' : ℕ) [Fact p.Prime] [NeZero n'] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p n') O]
variable {r k : ℕ} (F : Frames n' r)
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (hrk : r ≤ k) (g : Matrix (Fin k) (Fin k) (WF p n')) (c' Q : ℕ) :
    HasMultideg (SPtrue p n' O F hrk g c' Q) (eSP p n' F k c' Q) := by
  unfold HasMultideg SPtrue eSP R0 DtopProd
  refine dv_pol_mul _ _ _ _ (dv_pol_mul _ _ _ _ (dv_pol_pow _ _ ?_ _) ?_) ?_
  · exact pol_prod _ _ _ fun j _ => dv_pol_pow _ _ (Del_hom p n' O F g j) _
  · exact pol_prod _ _ _ fun j _ => dv_pol_pow _ _ (Del_hom p n' O F g j) _
  · exact pol_prod _ _ _ fun s _ => dv_pol_pow _ _ (Dtop_hom p n' O F hrk g s.val) _
end Formalism.MainNotions.Pf14
