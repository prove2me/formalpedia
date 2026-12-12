-- Prove2me | solution 1 for GlobalTheory.DatTransport.mem_homAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:24:30.442506+00:00
-- url     : https://prove2.me/submissions/05c234d1-cb95-4498-ac8e-7193b382db8e

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFrames
import Theorems.hex_c8.hex_f5.Thm_GlobalTheory_DatTransport_homAtP_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DatTransport
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}
namespace GlobalTheory.DatTransport
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 X.E))) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))
    (f : (Fin a → D.host.E) ≃ₗ[D.host.E] (Fin a → D.host.E)) (f' : (Fin b → D.host.E) ≃ₗ[D.host.E] (Fin b → D.host.E))
    (w : HomE D.host.E a b) :
    w ∈ homAt (S.map (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv s.iE)).toEmbedding)
        ((s.lat N).map (f.toLinearMap.restrictScalars (𝓞 D.host.E))) ((s.lat N').map (f'.toLinearMap.restrictScalars (𝓞 D.host.E))) ↔
      seamHom s (inFr f f' w) ∈ homAt S N N' := by
  constructor
  · intro h Q hQ
    exact (homAtP_iff s Q N N' f f' w).1 (h (seamP s Q) (Finset.mem_map_of_mem _ hQ))
  · intro h P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.1 hP
    exact (homAtP_iff s Q N N' f f' w).2 (h Q hQ)
end GlobalTheory.DatTransport
