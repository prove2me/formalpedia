-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.gamR_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:28:42.498928+00:00
-- url     : https://prove2.me/submissions/15d0a88c-6e35-4079-9230-b84b0fe7889a

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_a2.hex_cb.Thm_Formalism_ExponentWindows_E_S1_sm_le
import Theorems.hex_be.hex_8e.Thm_Formalism_ExponentWindows_E_S1_phiIt_sub
import Theorems.hex_2a.hex_e0.Thm_Formalism_ExponentWindows_E_S1_phiIt_lc
import Theorems.hex_6d.hex_81.Thm_Formalism_ExponentWindows_E_S1_gam_lc_smul
import Theorems.hex_89.hex_da.Thm_Formalism_ExponentWindows_E_S1_gam_phiIt
import Theorems.hex_04.hex_31.Thm_Formalism_ExponentWindows_E_S1_mem_pull
import Theorems.hex_9e.hex_57.Thm_Formalism_ExponentWindows_E_S1_gam_pull
import Theorems.hex_86.hex_bf.Thm_Formalism_ExponentWindows_E_S1_gam_sm_pull
import Theorems.hex_24.hex_76.Thm_Formalism_ExponentWindows_E_S1_phiIt_XM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution {Cu : Cuts n} {j M g sig : ℕ} (hB : B.Good j M g) (hL : L.Good Cu j M g sig)
    {c : ZMod n} (hc : c ∈ Cu.cuts) {z τ : V} (hz : z ∈ sm X (L.N c))
    (hτ : L.IsTr c j M g sig z τ) :
    B.lc ^ sig • L.phiIt c j z - (L.γ (c + (j : ZMod n)) τ - τ)
      ∈ sm (X ^ M) (L.N (c + (j : ZMod n))) := by
  obtain ⟨h1, -, -, h4, -, -, h7, -⟩ := hL
  obtain ⟨-, hB2, hB3⟩ := hB
  obtain ⟨hτP, K, v, hv, e1, e2⟩ := hτ
  apply h4 c hc
  apply h7 c hc K
  · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (mem_pull L c j (sm_le _ _ hz)))
      (Submodule.sub_mem _ (gam_pull L h1 c j hτP) hτP)
  · have key : B.lc ^ K • (B.lc ^ sig • L.phiIt c j z - (L.γ (c + (j : ZMod n)) τ - τ))
        = -(B.lc ^ sig • L.phiIt c j ((L.γ c v - v) - B.lc ^ K • z))
          - (L.γ (c + (j : ZMod n)) (B.lc ^ K • τ - B.lc ^ sig • L.phiIt c j v)
              - (B.lc ^ K • τ - B.lc ^ sig • L.phiIt c j v)) := by
      rw [phiIt_sub, phiIt_sub, phiIt_lc, map_sub, gam_lc_smul, gam_lc_smul,
        gam_phiIt L c _ j rfl]
      simp only [smul_sub, smul_smul, mul_comm (B.lc ^ K) (B.lc ^ sig)]
      abel
    rw [key]
    exact Submodule.sub_mem _
      (Submodule.neg_mem _ (Submodule.smul_mem _ _ (phiIt_XM L c j M hB3 e1)))
      (Submodule.sub_mem _ (gam_sm_pull L h1 c j hB2 e2) e2)
end Formalism.ExponentWindows.E.S1
