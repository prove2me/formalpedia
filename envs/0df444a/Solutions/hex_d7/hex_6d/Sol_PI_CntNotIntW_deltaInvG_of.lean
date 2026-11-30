-- Prove2me | solution 1 for PI.CntNotIntW.deltaInvG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:22:54.697769+00:00
-- url     : https://prove2.me/submissions/764812ae-f311-474c-bc62-f124cc72bfd4

import Mathlib
import Definitions.hex_e2.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDefs
import Definitions.hex_74.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
import Definitions.hex_2f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_FrIntGOfDelta
import Theorems.hex_92.hex_b2.Thm_PI_CntNotIntW_split_isSome

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.CntNotIntW
theorem _root_.solution (hL : LocDiff) (hD : DiffG) : DeltaInvG := by
  intro D δ M hA p g hs
  obtain ⟨t, ht, hne, -, hinv⟩ := hL D δ M hA p
  have hti : (D.s.atP p).ιF t ∈ 𝒪[(D.s.atP p).Fp] := hD D p (split_isSome hA p g hs) t ht
  have hι : (D.s.atP p).ιF t ≠ 0 := by
    intro h0; apply hne; rw [h0, mul_zero]
  have e : (δ p)⁻¹ = (D.s.atP p).ιF t * (δ p * (D.s.atP p).ιF t)⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hι, mul_one]
  rw [e]
  exact mul_mem hti hinv
end PI.CntNotIntW
