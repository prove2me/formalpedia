-- Prove2me | Theorems.hex_2e.hex_4b.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_relAlg
-- name    : Formalism.L2.SG.Pf.Carrier.JointQuot.relAlg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:36:38.077739+00:00
-- url     : https://prove2.me/theorems/2e4bf621-238a-5fd4-88e5-ca19f82f26f4
-- title:
--   Joint Quot: rel Alg
-- statement:
--   The Joint Quot construction uses the rel Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotRel.lean#L18-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotRel.lean#L18-L142

import Mathlib
import Definitions.hex_1e.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuot
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_a0.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotRel
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
variable {r : ℕ}

theorem Formalism.L2.SG.Pf.Carrier.JointQuot.relAlg (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (π : Fin (r + 1) → Fin (r + 1)) (hπ : ∀ a, π (π a) = a)
    (hP1 : ∀ c b, Z c b ≠ 0 ↔ c = π b)
    (hP2 : ∀ k : Fin r, ((π k.succ).val + 1 = (π k.castSucc).val ∧
        Z (π k.succ) k.succ = - Z (π k.castSucc) k.castSucc) ∨ (π k.castSucc).val < (π k.succ).val)
    (m U : Fin r → Fin (r + 1) → ℂ)
    (hA : ∀ a b, (∑ c : Fin r, if c.castSucc < a then conj (m c a) * Z c.castSucc b else 0) =
      ∑ c : Fin r, if c.castSucc < b then U c b * Z a c.castSucc else 0) :
    ∑ k : Fin r, (U k k.succ).re = - ∑ k : Fin r, (m k k.succ).re := by sorry
