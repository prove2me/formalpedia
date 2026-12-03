-- Prove2me | Theorems.hex_1c.hex_40.Thm_Formalism_L2_SG_Pf_WFL_fix_inv
-- name    : Formalism.L2.SG.Pf.WFL.fix_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:22:58.714406+00:00
-- url     : https://prove2.me/theorems/1c40d9f3-751c-5812-a6c2-fcefaf3d9689
-- title:
--   WFL: fix inv
-- statement:
--   The WFL construction uses the fix inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/QuotRaw.lean#L88-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/QuotRaw.lean#L88-L97

import Mathlib
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.WFL.fix_inv {n : ℕ} {ε : Fin n → Bool} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {a : Formalism.REAL.UJ ε}
    (ha : (∀ c, uMat a *ᵥ e c = e c) ∧ (∀ c, uMat a *ᵥ f c = f c) ∧ uMat a *ᵥ z = z) :
    (∀ c, uMat a⁻¹ *ᵥ e c = e c) ∧ (∀ c, uMat a⁻¹ *ᵥ f c = f c) ∧ uMat a⁻¹ *ᵥ z = z := by sorry
