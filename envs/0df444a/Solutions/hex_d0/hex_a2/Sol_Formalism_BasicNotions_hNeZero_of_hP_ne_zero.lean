-- Prove2me | solution 1 for Formalism.BasicNotions.hNeZero_of_hP_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:11:25.008832+00:00
-- url     : https://prove2.me/submissions/d4327253-4a9a-43fb-b049-c02c0a1e4886

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_6c.hex_05.Thm_Formalism_BasicNotions_not_dvd_conductor_of_inert
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7b.hex_cf.Thm_Formalism_HC_Frame_orderOf_iota
import Theorems.hex_0e.hex_7e.Thm_Formalism_HC_HostAx_frob_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
theorem _root_.solution (D : D7) (p : ℕ) (hp : p.Prime) (hc : Formalism.MainNotions.G.IsResidueClassZero D p)
    (h : Formalism.MainNotions.G.HEv D p) : HNeZero D.host p := by
  have hc' : primeClass D.host.toHostRaw p = PrimeClass.inertClass := hc
  have : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime p D.host.condN := hp.coprime_iff_not_dvd.2 (not_dvd_conductor_of_inert hp hc')
  intro P _ _ σ hσ
  have hne : ∃ g, g ∈ Formalism.MainNotions.G.frobSet D p := ⟨_, P, inferInstance, inferInstance, σ, hσ, rfl⟩
  obtain ⟨P₀, hP₀, hL₀, σ₀, hσ₀, hg₀⟩ := Classical.epsilon_spec hne
  have e1 := (D.host.frob_iff p hcop P σ).1 hσ
  have e2 := (D.host.frob_iff p hcop P₀ σ₀).1 hσ₀
  have h2 : (D.host.galE σ).2 = D.R.iota (Formalism.MainNotions.G.hP D p) := by
    unfold Formalism.MainNotions.G.hP
    rw [Formalism.HC.Frame.iota_iotaInv, ← hg₀, e1, e2]
  rw [h2, Formalism.HC.Frame.orderOf_iota]
  exact h
end Formalism.BasicNotions
