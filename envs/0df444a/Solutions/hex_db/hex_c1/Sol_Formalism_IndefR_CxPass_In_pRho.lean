-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In.pRho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:48:03.572242+00:00
-- url     : https://prove2.me/submissions/2a62a190-fc8e-4c06-a7b5-4fcbc4cd1c9d

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Theorems.hex_b8.hex_c9.Thm_Formalism_IndefR_CxPass_PassRep_mat_ext
import Theorems.hex_4a.hex_8c.Thm_Formalism_IndefR_CxPass_PassRep_rho_spec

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
open Formalism.IndefR.CxPass.In
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
namespace Formalism.IndefR.CxPass.In
theorem _root_.solution : I.PRho := by
  intro s H
  have hinj : ∀ y y' : Fin I.Sg.D → K, I.iCg (cpt I.A.fam.base.v0.embedding y) =
      I.iCg (cpt I.A.fam.base.v0.embedding y') → y = y' :=
    fun y y' h => cpt_injective _ (H.h2g.1 h)
  refine ⟨mat_ext _ _ fun x => hinj _ _ ?_, fun g h => mat_ext _ _ fun x => hinj _ _ ?_, rho_spec I H⟩
  · exact (rho_spec I H 1 x).trans (by rw [Matrix.one_mulVec, map_one]; rfl)
  · calc I.iCg (cpt I.A.fam.base.v0.embedding ((I.ρf (g * h)).mulVec x))
        = I.gE (g * h) (I.iCg (cpt I.A.fam.base.v0.embedding x)) := rho_spec I H (g * h) x
      _ = I.gE g (I.gE h (I.iCg (cpt I.A.fam.base.v0.embedding x))) := by rw [map_mul]; rfl
      _ = I.gE g (I.iCg (cpt I.A.fam.base.v0.embedding ((I.ρf h).mulVec x))) :=
          congrArg (I.gE g) (rho_spec I H h x).symm
      _ = I.iCg (cpt I.A.fam.base.v0.embedding ((I.ρf g).mulVec ((I.ρf h).mulVec x))) :=
          (rho_spec I H g _).symm
      _ = I.iCg (cpt I.A.fam.base.v0.embedding ((I.ρf g * I.ρf h).mulVec x)) := by rw [Matrix.mulVec_mulVec]
end Formalism.IndefR.CxPass.In
