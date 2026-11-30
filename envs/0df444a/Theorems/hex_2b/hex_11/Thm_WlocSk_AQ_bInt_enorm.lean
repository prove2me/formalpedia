-- Prove2me | Theorems.hex_2b.hex_11.Thm_WlocSk_AQ_bInt_enorm
-- name    : WlocSk.AQ.bInt_enorm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:11:24.448289+00:00
-- url     : https://prove2.me/theorems/2b1194f3-1801-5687-8eb8-5778b601e01c
-- title:
--   AQ: b Int enorm
-- statement:
--   The AQ construction uses the b Int enorm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/WavePacketL1L2OfHypotheses.lean#L93-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/WavePacketL1L2OfHypotheses.lean#L93-L105

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal Classical
open WlocSk
open WlocSk.AQ
variable {k r : ℕ}
attribute [local instance] WlocSk.AQ.instAlgCLM
attribute [local instance] WlocSk.AQ.instModCLM
variable {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {σ : Mat k r → (H →L[ℂ] H)} {Vp : Type} [NormedAddCommGroup Vp]
  [InnerProductSpace ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)}

theorem WlocSk.AQ.bInt_enorm (hσ : IsURepOn (Gr k r) σ) {x : Mat k r} (hx : x ∈ Gr k r) (w' w : H) (ξ : Vp)
    (p : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r) (hpG : Matrix.of p.1 * Matrix.of p.2 ∈ Gr k r)
    (hψ : ‖psiGen k r z c (Matrix.of p.2)‖ = 1) (hπ : ‖π (Matrix.of p.1)⁻¹ ξ‖ = ‖ξ‖) :
    ‖bInt z c σ π w' ξ (σ x w) p‖ₑ = ‖ξ‖ₑ * ‖⟪w', σ (Matrix.of (mulP p) * x) w⟫_ℂ‖ₑ := by sorry
