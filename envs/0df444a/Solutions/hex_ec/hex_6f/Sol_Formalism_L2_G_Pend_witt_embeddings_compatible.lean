-- Prove2me | solution 1 for Formalism.L2.G.Pend.witt_embeddings_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:42:23.597157+00:00
-- url     : https://prove2.me/submissions/d8987dc7-8844-4ea2-9a3a-69492a0361a2

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_09.hex_b3.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittEmbeddingsCompatible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_45.hex_6c.Thm_Formalism_L2_G_iC_alg
import Theorems.hex_c9.hex_af.Thm_Formalism_L2_G_intermediate_map_witt_quadratic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}
variable {n : ℕ} (f : K0 p →+* ℂ_[p]) (hf : ∀ x : WW p, ‖f (algebraMap (WW p) (K0 p) x)‖ ≤ 1)
  (L : IntermediateField (KO p n) (Om p n)) [FiniteDimensional (KO p n) L]
namespace Formalism.L2.G.Pend
theorem _root_.solution (a : W2 p n) :
    embLC f L (algebraMap (OO p n) L (algebraMap (W2 p n) (OO p n) a)) =
      f (algebraMap (WW p) (K0 p) (gWW p n a)) := by
  show iC f (gL L _) = _
  rw [intermediate_map_witt_quadratic, iC_alg]
end Formalism.L2.G.Pend
