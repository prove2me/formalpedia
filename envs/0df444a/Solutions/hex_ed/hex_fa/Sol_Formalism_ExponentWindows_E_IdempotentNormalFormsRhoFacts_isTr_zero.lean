-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.isTr_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:46:41.529417+00:00
-- url     : https://prove2.me/submissions/d7165155-99ab-4905-a6c0-94333ff1ec65

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Theorems.hex_40.hex_0f.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_lc
import Theorems.hex_02.hex_06.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_XM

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
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
variable {L}
namespace Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
theorem _root_.solution {c : ZMod n} {j M g sig : ℕ} {τ : V}
    (h3 : ((⇑B.φ)^[j] X) ^ M ∈ Ideal.span {B.ff j M g})
    (h6 : ∀ v ∈ sm X (L.N c), L.γ c v - v ∈ sm (X ^ M) (L.N c) →
      ∃ K : ℕ, B.lc ^ K • v ∈ sm (X ^ M) (L.N c))
    (h7 : ∀ (K : ℕ), ∀ v ∈ L.pull c j, B.lc ^ K • v ∈ sm (B.ff j M g) (L.pull c j) →
      v ∈ sm (B.ff j M g) (L.pull c j))
    (h : L.IsTr c j M g sig 0 τ) : τ ∈ sm (B.ff j M g) (L.pull c j) := by
  obtain ⟨hτ, K, v, hv, hz, hf⟩ := h
  rw [smul_zero, sub_zero] at hz
  obtain ⟨K', hK'⟩ := h6 v hv hz
  have h1 : L.phiIt c j (B.lc ^ K' • v) ∈ sm (B.ff j M g) (L.pull c j) := phiIt_XM L h3 hK'
  rw [phiIt_lc] at h1
  refine h7 (K' + K) τ hτ ?_
  have e : B.lc ^ (K' + K) • τ =
      B.lc ^ K' • (B.lc ^ K • τ - B.lc ^ sig • L.phiIt c j v) +
        B.lc ^ sig • (B.lc ^ K' • L.phiIt c j v) := by
    rw [pow_add]
    (((try simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_comm, mul_left_comm, mul_assoc]) <;> abel))
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ h1)
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
