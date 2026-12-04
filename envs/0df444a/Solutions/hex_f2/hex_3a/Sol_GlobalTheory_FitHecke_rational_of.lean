-- Prove2me | solution 1 for GlobalTheory.FitHecke.rational_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:02:00.559959+00:00
-- url     : https://prove2.me/submissions/c210b263-34f3-4470-908f-97eee26f2b84

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Theorems.hex_89.hex_79.Thm_GlobalTheory_FitHecke_mem_locs_self
import Theorems.hex_96.hex_1a.Thm_GlobalTheory_FitHecke_genAt_of_splitOut
import Theorems.hex_ba.hex_32.Thm_GlobalTheory_FitHecke_real_transport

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
theorem _root_.solution (T : NormalizedLocalCompatibility D M) : HeckeRational D M := by
  intro i v k s ϖ hv hc hu hk1 hk2 x
  have hi := mem_locs_self (D := D) i
  have hg := genAt_of_splitOut T hv hk1 hk2
  have a1 := (D.nd.j_range i).1
  have a2 := (D.nd.j_range i).2
  exact ⟨_, real_transport (M := M) a1 a2 (T.B.hL (D.nd.j i) (D.nd.w i) v k) s ϖ k
    (T.B.hL_def (D.nd.j i) (D.nd.w i) a1 a2 v k s ϖ hg hc hu) (D.nd.mu i) (D.nd.j i) (mtL_eq D hi) (D.nd.mu_w i) rfl
    a1 a2 x⟩
end GlobalTheory.FitHecke
