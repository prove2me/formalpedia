-- Prove2me | solution 1 for Formalism.L2.G.Model.toNat_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:52:42.800033+00:00
-- url     : https://prove2.me/submissions/c76d0635-b8d7-4515-98e7-123a0e119910

import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.L2.G.Model
theorem _root_.solution {m : ℕ} (lam : Fin (m + 1) → ℤ) (h : Antitone lam) :
    Antitone fun t => (lam t - lam (Fin.last m)).toNat := by
  intro a b hab
  have := h hab
  show (lam b - lam (Fin.last m)).toNat ≤ (lam a - lam (Fin.last m)).toNat
  omega
end Formalism.L2.G.Model
