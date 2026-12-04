-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalarFramePf.bcP_mem_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:49:57.972154+00:00
-- url     : https://prove2.me/submissions/14aef6f8-aec3-4566-a54a-af0a2bc62900

import Mathlib
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_2b.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfB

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
theorem _root_.solution (u : Fin (D.R.rS + 1) → (VS D).V) (c : Fin (D.R.rS + 1) → (D.s.atP p).Ep)
    (hc : ∀ a, IsUnit (c a)) {x : (VS D).V}
    (hx : x ∈ Submodule.span D.host.E (Set.range fun a : Fin D.R.rS => u a.castSucc)) :
    baseChange₂ D p x ∈ (locH Z p).X (fun a => c a • baseChange₂ D p (u a)) := by
  show baseChange₂ D p x ∈ Submodule.span (D.s.atP p).Ep
    (Set.range fun a : Fin D.R.rS => c a.castSucc • baseChange₂ D p (u a.castSucc))
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    show baseChange₂ D p (u a.castSucc) ∈ _
    have h1 : baseChange₂ D p (u a.castSucc) =
        (((hc a.castSucc).unit⁻¹ : ((D.s.atP p).Ep)ˣ) : (D.s.atP p).Ep) • (c a.castSucc • baseChange₂ D p (u a.castSucc)) := by
      rw [smul_smul, IsUnit.val_inv_mul, one_smul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul e y _ hy => rw [baseChange_smul₂]; exact Submodule.smul_mem _ _ hy
end Formalism.L2.SG.Pf.ScalarFramePf
