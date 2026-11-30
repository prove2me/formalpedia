-- Prove2me | Theorems.hex_3d.hex_00.Thm_Formalism_L2_SG_Pf_WFL_HNset_of_inS
-- name    : Formalism.L2.SG.Pf.WFL.HNset_of_inS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:56:30.71044+00:00
-- url     : https://prove2.me/theorems/3d002403-bff2-561d-b589-ece4dc1f4ef6
-- title:
--   WFL: HNset of in S
-- statement:
--   The WFL construction uses the HNset of in S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/BesselLevi.lean#L149-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/BesselLevi.lean#L149-L178

import Mathlib
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open scoped InnerProductSpace
set_option linter.unusedSimpArgs false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
variable {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ}

theorem Formalism.L2.SG.Pf.WFL.HNset_of_inS (hLevi : BesselLevi) (hF : IsFrameJ ε e f wf z0) {T : ℝ} (hT : 0 < T)
    {z : Fin (2 * r + k + 1) → ℂ} (hz : Qm e f wf z0 *ᵥ zBv k r T = z) {s : Formalism.REAL.UJ ε}
    (hs : InS e z (uMat s)) : s ∈ HNset ε e f wf z0 (zBv k r T) := by sorry
