-- Prove2me | solution 1 for Formalism.IndefR.CxPass.PassRep3.rho_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:45:58.759979+00:00
-- url     : https://prove2.me/submissions/d645c71d-3a83-45b8-b1d8-dde06e8acaee

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Definitions.hex_8d.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoSpec
import Theorems.hex_18.hex_d3.Thm_Formalism_IndefR_CxPass_PassRep3_rho_y
import Theorems.hex_11.hex_cc.Thm_Formalism_IndefR_CxPass_PassRep3_iCg_of_y
import Theorems.hex_72.hex_e5.Thm_Formalism_IndefR_CxPass_PassRep_iCg_of_y
import Theorems.hex_2d.hex_31.Thm_Formalism_IndefR_CxPass_PassRep_relK
import Theorems.hex_2d.hex_0b.Thm_Formalism_IndefR_CxPass_PassRep_rho_y


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.PassRep3
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (I : In3 K G Pl0 I0 Ty T m)
namespace Formalism.IndefR.CxPass.PassRep3
theorem _root_.solution {s : ℕ} (H : I.Hyp s) (g : G) (x : Fin I.Sg.D → K) :
    I.iCg (cpt I.A3.fam3.base3.v0.embedding ((I.ρf g).mulVec x)) =
      I.gE g (I.iCg (cpt I.A3.fam3.base3.v0.embedding x)) := by
  have hg : ∀ x : Fin I.Sg.D → K, ∃ y : Fin I.Sg.D → K, I.iCg (cpt I.A3.fam3.base3.v0.embedding y) =
      ((I.gE g).comp I.iCg) (cpt I.A3.fam3.base3.v0.embedding x) := by
    intro x
    obtain ⟨y, hy⟩ := PassRep3.rho_y I H g x
    exact ⟨y, PassRep3.iCg_of_y I H g x y hy⟩
  exact (PassRep.relK I.A3.fam3.base3.v0.embedding I.iCg ((I.gE g).comp I.iCg) H.h2g.1 hg).2 x
end Formalism.IndefR.CxPass.PassRep3
