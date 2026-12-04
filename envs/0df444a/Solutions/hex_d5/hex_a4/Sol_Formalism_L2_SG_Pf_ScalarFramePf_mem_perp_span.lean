-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalarFramePf.mem_perp_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:20:41.999182+00:00
-- url     : https://prove2.me/submissions/29a30967-3e15-441a-9359-6d8cfa8dab56

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Theorems.hex_5f.hex_a5.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_add_right
import Theorems.hex_de.hex_6f.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_smul_right
import Theorems.hex_01.hex_31.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_zero_right
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)
namespace Formalism.L2.SG.Pf.ScalarFramePf
theorem _root_.solution (s : Set V) (v : V) :
    v ∈ H.perp (Submodule.span E s) ↔ ∀ x ∈ s, H.h v x = 0 := by
  have key : ∀ S : Submodule E V, v ∈ H.perp S ↔ ∀ x ∈ S, H.h v x = 0 := fun S => Iff.rfl
  rw [key]
  constructor
  · intro hv x hx
    exact hv x (Submodule.subset_span hx)
  · intro hs x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hs y hy
    | zero => exact h_zero_right H v
    | add y z _ _ hy hz => rw [h_add_right H, hy, hz, add_zero]
    | smul a y _ hy => rw [h_smul_right H, hy, mul_zero]
end Formalism.L2.SG.Pf.ScalarFramePf
