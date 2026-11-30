-- Prove2me | solution 1 for GlobalTheory.Proof.IdempotentLatticeSequence.primeOf_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:47:22.030451+00:00
-- url     : https://prove2.me/submissions/54cb459e-ed78-4db5-b115-52804f80c4c3

import Mathlib
import Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetsPairing
import Definitions.hex_34.hex_a3.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_DualBasesOfSeries
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_24.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemPrimeOf
import Theorems.hex_5b.hex_50.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_natCast_mem_primeOf
import Theorems.hex_43.hex_f6.Thm_GlobalTheory_Proof_IdempotentLatticeSequence_primeOf_isPrime
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.IdempotentLatticeSequence
namespace GlobalTheory.Proof.IdempotentLatticeSequence
theorem _root_.solution {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E] (φ : E →+* ℂ_[p]) :
    (primeOf φ).IsMaximal := by
  refine (primeOf_isPrime φ).isMaximal ?_
  intro h
  have hp := natCast_mem_primeOf φ
  rw [h, Ideal.mem_bot] at hp
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp
end GlobalTheory.Proof.IdempotentLatticeSequence
