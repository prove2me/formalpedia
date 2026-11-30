-- Prove2me | solution 1 for Formalism.MainNotions.FamCore.level_primes_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:27:45.889398+00:00
-- url     : https://prove2.me/submissions/e2370ed7-60b3-4d2a-9fdb-a6b93bad7048

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions
namespace FamCore
theorem _root_.solution {eps : ℝ} (Fm : FamCore eps) (x : ℝ) (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word) :
    (Fm.L x i).AdmT u ((Fm.D x i).mem u).A.T :=
  ⟨((Fm.D x i).mem u).A.T_prime, ((Fm.D x i).T_win u).1, ((Fm.D x i).T_win u).2, (Fm.D x i).T_norm u,
    ((Fm.D x i).T_ne_pde u).1, ((Fm.D x i).T_ne_pde u).2⟩
end FamCore
end Formalism.MainNotions
