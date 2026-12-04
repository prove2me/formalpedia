-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalarFramePf.betaP_symm_mem_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:58:46.440263+00:00
-- url     : https://prove2.me/submissions/19829250-bb06-48dc-825a-5003e9f40314

import Mathlib
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_2b.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfB
import Theorems.hex_43.hex_78.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_symm_bc
import Theorems.hex_ea.hex_32.Thm_Formalism_L2_SG_Pf_ScalarFramePf_bcP_mem_X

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
variable {D : D7} (Z : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.ScalarFramePf
theorem _root_.solution (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (u v : Fin (D.R.rS + 1) → (VS D).V)
    (c : Fin (D.R.rS + 1) → (D.s.atP p).Ep) (hc : ∀ a, IsUnit (c a))
    (hmap : ∀ a : Fin D.R.rS, β.symm (v a.castSucc) ∈
      Submodule.span D.host.E (Set.range fun b : Fin D.R.rS => u b.castSucc))
    {x : Vp D p} (hx : x ∈ (locH Z p).X (fun a => c a • baseChange₂ D p (v a))) :
    (betaP p β).symm x ∈ (locH Z p).X (fun a => c a • baseChange₂ D p (u a)) := by
  show (betaP p β).symm x ∈ Submodule.span (D.s.atP p).Ep
    (Set.range fun a : Fin D.R.rS => c a.castSucc • baseChange₂ D p (u a.castSucc))
  replace hx : x ∈ Submodule.span (D.s.atP p).Ep
      (Set.range fun a : Fin D.R.rS => c a.castSucc • baseChange₂ D p (v a.castSucc)) := hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    show (betaP p β).symm (c a.castSucc • baseChange₂ D p (v a.castSucc)) ∈ _
    rw [map_smul, betaP_symm_bc]
    exact Submodule.smul_mem _ _ (bcP_mem_X Z p u c hc (hmap a))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul e y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
end Formalism.L2.SG.Pf.ScalarFramePf
