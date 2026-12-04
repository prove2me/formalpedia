-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.reduction_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:06:45.142724+00:00
-- url     : https://prove2.me/submissions/b5496868-1c13-4a9a-a5c6-46b85379ca2c

import Definitions.hex_8c.hex_a7.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_CharacterFactorUnitaryAction
import Definitions.hex_3b.hex_32.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_ReductionOf
import Theorems.hex_c5.hex_d2.Thm_Formalism_L2_PairingIndexBounds_Eq_e3a
import Theorems.hex_98.hex_15.Thm_Formalism_L2_PairingIndexBounds_Eq_e3b
import Theorems.hex_1e.hex_75.Thm_Formalism_L2_PairingIndexBounds_Eq_character_factor_change_left
import Theorems.hex_ec.hex_e5.Thm_Formalism_L2_PairingIndexBounds_Eq_character_factor_change_right
import Theorems.hex_a6.hex_84.Thm_Formalism_L2_PairingIndexBounds_Eq_character_factor_unitary_action
import Theorems.hex_c5.hex_24.Thm_Formalism_L2_PairingIndexBounds_Eq_e1path
import Theorems.hex_77.hex_e2.Thm_Formalism_L2_PairingIndexBounds_Eq_e2path
import Theorems.hex_dd.hex_6f.Thm_Formalism_L2_PairingIndexBounds_Eq_pull_comp
import Theorems.hex_49.hex_f5.Thm_Formalism_L2_PairingIndexBounds_Eq_pull_smul
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_cd.hex_cc.Thm_P2M_Formalism_L2_PairingIndexBounds_Eq_Iop_smul__915caac60824


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {B : Ker.Base D cc δ}
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution (hM : DetMul D) (hS : DetSmul D) (hU : NormOneUnitIdeal D) (hSm : SmulSD D)
    (χ : TaylorLogMetric.IdE D → ℂ) (hχ : TaylorLogMetric.IsChi D χ) (hL : B.LatAll)
    (h0 : ∀ N N', Even N → Even N' → B.ThZeroMem N N')
    (hSq : SqP D B.tor) (hTL : Tr0L D B.tor) (hTR : Tr0R D B.tor) (hP : PullIop D B.tor) (hJ1 : J1 B) (hJ2 : J2 B) :
    B.EqP χ := by
  letI := D.host.cmStar
  refine ⟨?_, ?_, ?_⟩
  · intro N N' L L' hN hN' γ γ'
    have h1 := hSm N' L'.1 γ' L'.2
    show TaylorLogMetric.pull D B.tor _ _ (Ker.Base.chiFac χ N N' L.1 L'.1 • B.thMoved N N' L.1 L'.1) =
      Ker.Base.chiFac χ N N' _ _ • B.thMoved N N' _ _
    rw [pull_smul, pull_comp, e3b hP hSq hTR hSm hL hJ2 hN hN' (h0 N N' hN hN') γ' L.1 L'.1 L.2 L'.2, pull_smul,
      e3a hP hTL hSm hL hJ1 hN hN' (h0 N N' hN hN') γ L.1 _ L.2 h1, smul_smul, smul_smul,
      character_factor_unitary_action χ hχ hS hU hN hN' L.1 L'.1 γ γ' L.2 L'.2]
    congr 1
    ring
  · intro N N' L L' L'' hN hN'
    funext z
    show Ker.Base.chiFac χ N N' L.1 L''.1 * B.thMoved N N' L.1 L''.1 z =
      χ (TaylorLogMetric.detId D L'.1 L''.1) ^ (-((N / 2 : ℕ) : ℤ)) *
        TaylorLogMetric.Iop D B.tor _ _ (fun v => Ker.Base.chiFac χ N N' L.1 L'.1 * B.thMoved N N' L.1 L'.1 v) z
    rw [Iop_smul', e1path hSq hTR hL hN hN' (h0 N N' hN hN') L.2 L'.2 L''.2,
      character_factor_change_right χ hχ hM hN' L.1 L'.2 L''.2]
    ring
  · intro N N' L L₁ L' hN hN'
    funext z
    show Ker.Base.chiFac χ N N' L₁.1 L'.1 * B.thMoved N N' L₁.1 L'.1 z =
      χ (TaylorLogMetric.detId D L.1 L₁.1) ^ (((N' / 2 : ℕ) : ℤ)) *
        TaylorLogMetric.Iop D B.tor _ _ (fun v => Ker.Base.chiFac χ N N' L.1 L'.1 * B.thMoved N N' L.1 L'.1 v) z
    rw [Iop_smul', e2path hSq hTL hL hN hN' (h0 N N' hN hN') L.2 L₁.2 L'.2,
      character_factor_change_left χ hχ hM hN L'.1 L.2 L₁.2]
    ring
end Formalism.L2.PairingIndexBounds.Eq
