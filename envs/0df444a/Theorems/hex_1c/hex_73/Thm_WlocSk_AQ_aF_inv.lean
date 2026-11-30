-- Prove2me | Theorems.hex_1c.hex_73.Thm_WlocSk_AQ_aF_inv
-- name    : WlocSk.AQ.aF_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:21:46.793827+00:00
-- url     : https://prove2.me/theorems/1c7376a1-818d-50ca-a94b-0aaaae9127c9
-- title:
--   AQ: a F inv
-- statement:
--   The AQ construction uses the a F inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/WavePacketL1L2OfHypotheses.lean#L349-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/WavePacketL1L2OfHypotheses.lean#L349-L360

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
variable {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {u : Fin k → ℝ} {v : Fin (k - 1) → ℝ}
  {b : Fin (2 * r + 2) → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  [FiniteDimensional ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)} {w : H}
  {μG μS ν μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)}

theorem WlocSk.AQ.aF_inv (hSG : SGrp) (hWR : WRightInv) (hNU : NUnimod) (hyp : Hyp k r z c u v b σ π w μG μS ν μW μN)
    (w' : H) {h m : Mat k r} (hh : h ∈ Formalism.QuantumDeterminants.UWset k r z) (hm : m ∈ Formalism.QuantumDeterminants.Nset k r) (x : Mat k r) :
    aF σ w' w μW μN (h * m * x) = aF σ w' w μW μN x := by sorry
