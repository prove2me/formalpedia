-- Prove2me | solution 1 for GlobalTheory.FitHecke.Q_same_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:55:54.097431+00:00
-- url     : https://prove2.me/submissions/63830b35-5b6f-4bdb-a2be-ce9cdbec6794

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Theorems.hex_89.hex_79.Thm_GlobalTheory_FitHecke_mem_locs_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
variable {D : D7} {M : MtFam D}
namespace GlobalTheory.FitHecke
theorem _root_.solution (T : NormalizedLocalCompatibility D M) (hQc : ∀ j j' w, T.B.Qc j w = T.B.Qc j' w) (i i' : D.nd.Loc)
    (hw : D.nd.w i = D.nd.w i') : D.nd.Q i = D.nd.Q i' := by
  rw [T.Q_eq _ _ i (mem_locs_self i), T.Q_eq _ _ i' (mem_locs_self i'), hw, hQc]
end GlobalTheory.FitHecke
