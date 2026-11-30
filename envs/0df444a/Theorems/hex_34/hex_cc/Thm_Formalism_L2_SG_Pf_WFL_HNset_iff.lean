-- Prove2me | Theorems.hex_34.hex_cc.Thm_Formalism_L2_SG_Pf_WFL_HNset_iff
-- name    : Formalism.L2.SG.Pf.WFL.HNset_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:56:29.527081+00:00
-- url     : https://prove2.me/theorems/34cce26c-5d1b-5428-accf-a5e2533dfe1a
-- title:
--   WFL: HNset iff
-- statement:
--   The WFL construction uses the HNset iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/BesselLevi.lean#L117-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/BesselLevi.lean#L117-L141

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

theorem Formalism.L2.SG.Pf.WFL.HNset_iff (hF : IsFrameJ ε e f wf z0) {zB z : Fin (2 * r + k + 1) → ℂ} (hz : Qm e f wf z0 *ᵥ zB = z)
    (hzB : ∀ i : Fin (2 * r + k + 1), i.val < r ∨ r + k < i.val → zB i = 0) (hz0 : ∃ t : ℂ, z0 = t • z)
    (s : Formalism.REAL.UJ ε) :
    s ∈ HNset ε e f wf z0 zB ↔ ∃ h n : Formalism.REAL.UJ ε, s = h * n ∧ (∀ a, uMat h *ᵥ e a = e a) ∧
      (∀ a, uMat h *ᵥ f a = f a) ∧ uMat h *ᵥ z = z ∧ InN ε e z (uMat n) := by sorry
