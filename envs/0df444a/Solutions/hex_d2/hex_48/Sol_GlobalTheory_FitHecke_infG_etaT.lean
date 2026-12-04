-- Prove2me | solution 1 for GlobalTheory.FitHecke.infG_etaT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:26:23.556007+00:00
-- url     : https://prove2.me/submissions/b65d87cc-b4be-4055-8695-3bdeafd73306

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily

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
open Formalism.L2.Host
namespace GlobalTheory.FitHecke
theorem _root_.solution {D : D7} {cf : CharFrame D} (chr : CharSide D cf) (t : D.what₂.Tau) :
    D.naut.infG D.naut.etaT (embT D t) = {((1 / 2 : ℚ) : ℂ)} := by
  have h : (chr.e1 D.naut.etaT).1.HasInfQ (embPsi D.host) (fun _ => 1 / 2) := by
    rw [chr.etaT]
    exact ⟨fun _ => 1, fun _ => by norm_num, cf.isEta.inf⟩
  exact (chr.infG _ _ h (D.eTau t)).1
end GlobalTheory.FitHecke
