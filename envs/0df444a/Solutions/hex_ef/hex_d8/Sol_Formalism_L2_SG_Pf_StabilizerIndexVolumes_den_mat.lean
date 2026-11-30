-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.den_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:40:56.913042+00:00
-- url     : https://prove2.me/submissions/17b242b6-0df9-4014-b3ac-e594f1eb0a85

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bf.hex_16.Def_Lemmata_GeneralBFactThirdVersion_Imports
import Definitions.hex_16.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_NatSmulMem
import Theorems.hex_81.hex_a6.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_den_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n E) :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ i j, IntE ((k : E) * A i j) := by
  obtain ⟨k, hk, h⟩ := den_fin (fun p : m × n => A p.1 p.2)
  exact ⟨k, hk, fun i j => h (i, j)⟩
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
