-- Prove2me | Theorems.hex_11.hex_a7.Thm_Mata2024_Bridges_switchBarrierMatchesCanonical
-- name    : Mata2024.Bridges.switchBarrierMatchesCanonical
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:12:05.689759+00:00
-- url     : https://prove2.me/theorems/11a7d0c8-3274-5636-913f-5eab45a726c1
-- title:
--   Any switching barrier policy equals the canonical segment cash formula
-- statement:
--   Any switching barrier policy equals the canonical segment cash formula. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchBarrierMatchesCanonical {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b)
    (π : Policy Ω) (hπ : IsSwitchBarrier S i b x π) :
    ∀ᵐ ω ∂S.Pmap i,
      let τ (n : ℕ) := (epoch S n ω : ℝ)
      let d (n : ℕ) := τ (n+1)-τ n
      let J (n : ℕ) := S.state n ω
      let W (n : ℕ) := S.driver (n,J n) ω
      let y (n : ℕ) (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+W n s.toNNReal
      let CL (n : ℕ) (z : ℝ) (s : ℝ) := if 0 < b (J n) then Lst (y n z) (b (J n)) (s.toNNReal : ℝ)
        else (variationOnFromTo (W n) univ 0 s.toNNReal+W n s.toNNReal)/2+max z 0
      let CR (n : ℕ) (z : ℝ) (s : ℝ) := if 0 < b (J n) then Rst (y n z) (b (J n)) (s.toNNReal : ℝ)
        else (variationOnFromTo (W n) univ 0 s.toNNReal-W n s.toNNReal)/2+max (-z) 0
      let l (n : ℕ) (z : ℝ) := leftLim (CL n z) (d n)
      let r (n : ℕ) (z : ℝ) := leftLim (CR n z) (d n)
      let z : ℕ → ℝ := Nat.rec x (fun n y => y+W n (d n).toNNReal+S.mark (n,J n,J (n+1)) ω-l n y+r n y)
        ∀ t : ℝ≥0, let n := segmentIndex S t ω
          π.L t ω = (∑ j ∈ Finset.range n,l j (z j)) + CL n (z n) ((t : ℝ)-τ n) ∧
          π.R t ω = (∑ j ∈ Finset.range n,r j (z j)) + CR n (z n) ((t : ℝ)-τ n) := by sorry
