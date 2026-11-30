-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.unprojected_bound_of_K2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:41:21.405657+00:00
-- url     : https://prove2.me/submissions/9491bbd5-5829-4df8-be27-a2774762102a

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Theorems.hex_05.hex_a6.Thm_Formalism_MainNotions_BridgeLemma_q_hs_add_le
import Theorems.hex_36.hex_fa.Thm_Formalism_MainNotions_BridgeLemma_q_Dst_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 : ℝ) :
    FrobeniusProjectedBounds.ConditionalUnprojectedFrobeniusBound D large₂ C' Cl Cg cb Cu cT CT C0 := by
  intro h3 hb hH u
  have k2 := h3 hH u
  have k0 := hb hH u
  have hw := (hH.2.1.2.2.2.2.2.2.2.2.2.1 u).2
  have e : KD D u u - ContinuousLinearMap.id ℂ (D.s.Cu u) =
      (Kmat D.s u u - FrobeniusProjectedBounds.Kpp D u u - ContinuousLinearMap.id ℂ (D.s.Cu u)) + FrobeniusProjectedBounds.Kpp D u u := by
    unfold KD; abel
  unfold hsDiagAllD
  rw [e]
  refine le_trans (q_hs_add_le _ _) ?_
  have hG : 0 < FrobeniusProjectedBounds.Gam D := lt_trans one_pos (D.mem D.u₀).A.one_lt_gammaP
  have hD := q_Dst_pos D
  have hd : (0 : ℝ) ≤ FrobeniusProjectedBounds.du D u := Nat.cast_nonneg _
  rw [D.GamP_eq u] at hw
  have hz : (D.mem D.u₀).A.GamP ^ (-2 : ℤ) = ((D.mem D.u₀).A.GamP ^ 2)⁻¹ := by
    rw [zpow_neg]; norm_cast
  rw [hz] at hw
  have key : FrobeniusProjectedBounds.Gam D * FrobeniusProjectedBounds.du D u ^ 2 / FrobeniusProjectedBounds.Dst D ≤ C0 / FrobeniusProjectedBounds.Gam D * FrobeniusProjectedBounds.du D u := by
    have h1 : FrobeniusProjectedBounds.du D u / FrobeniusProjectedBounds.Dst D ≤ (FrobeniusProjectedBounds.Gam D ^ 2)⁻¹ * C0 := by
      rw [div_le_iff₀ hD]
      calc FrobeniusProjectedBounds.du D u ≤ ((D.mem D.u₀).A.GamP ^ 2)⁻¹ * D.what₂.Dstar * C0 := hw
        _ = (FrobeniusProjectedBounds.Gam D ^ 2)⁻¹ * C0 * FrobeniusProjectedBounds.Dst D := by unfold FrobeniusProjectedBounds.Gam FrobeniusProjectedBounds.Dst; ring
    calc FrobeniusProjectedBounds.Gam D * FrobeniusProjectedBounds.du D u ^ 2 / FrobeniusProjectedBounds.Dst D
        = FrobeniusProjectedBounds.Gam D * FrobeniusProjectedBounds.du D u * (FrobeniusProjectedBounds.du D u / FrobeniusProjectedBounds.Dst D) := by ring
      _ ≤ FrobeniusProjectedBounds.Gam D * FrobeniusProjectedBounds.du D u * ((FrobeniusProjectedBounds.Gam D ^ 2)⁻¹ * C0) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hG.le hd)
      _ = C0 / FrobeniusProjectedBounds.Gam D * FrobeniusProjectedBounds.du D u := by field_simp
  unfold FrobeniusProjectedBounds.eF
  have e2 : (2 * C0 / FrobeniusProjectedBounds.Gam D + 2 * Real.exp (-(FrobeniusProjectedBounds.kR D * FrobeniusProjectedBounds.fR D * Real.log (FrobeniusProjectedBounds.kR D)))) * FrobeniusProjectedBounds.du D u =
      2 * (C0 / FrobeniusProjectedBounds.Gam D * FrobeniusProjectedBounds.du D u) +
        2 * (FrobeniusProjectedBounds.du D u * Real.exp (-(FrobeniusProjectedBounds.kR D * FrobeniusProjectedBounds.fR D * Real.log (FrobeniusProjectedBounds.kR D)))) := by ring
  rw [e2]
  linarith
end Formalism.MainNotions.BridgeLemma
