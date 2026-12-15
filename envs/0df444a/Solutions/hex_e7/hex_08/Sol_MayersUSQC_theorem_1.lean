-- Prove2me | solution 1 for MayersUSQC.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:40:18.602286+00:00
-- url     : https://prove2.me/submissions/b0408b04-4f92-47fb-8e26-e1e0f55d05b8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b8.hex_48.Def_MayersUSQC_Protocol
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling
import Theorems.hex_d1.hex_76.Thm_MayersUSQC_lemma_1
import Theorems.hex_4e.hex_3c.Thm_MayersUSQC_theorem_1_core_pos
import Theorems.hex_81.hex_ef.Thm_MayersUSQC_theorem_1_mmax_zero

open MayersUSQC

theorem solution (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT) (hpT1 : P.pT ≤ 1)
    (hε : 0 < P.ε) (hτ : 0 < P.τ) (rule : CodeRule N) (X1 : PubPre N → Prop)
    {bS e J : Type} [Fintype bS] [DecidableEq bS] [Fintype e] [DecidableEq e] [Fintype J]
    (B : (Fin N → Bool) → Outcome N → Matrix bS bS ℂ) (hB : IsBobDetector B)
    (hdet : DetectorAssumption B) (S : EveStrategy N rule bS e J) :
    let μ := fictiveMu P.δ P.pT (1 - P.pT) P.ε P.nOmin
    let γ := Real.sqrt μ
    let η := 2 * Real.sqrt γ + γ
    let lam := (2 : ℝ) ^ (-(P.τ * P.nEmin))
    let ξ := γ + lam + η + 2 * Real.sqrt (2 * η)
    let σ := η + Real.sqrt (2 * η)
    privacySum (origLaw P rule X1 B S false) ≤ σ / Real.log 2 + (P.mmax : ℝ) * ξ := by
  let μ := fictiveMu P.δ P.pT (1 - P.pT) P.ε P.nOmin
  let γ := Real.sqrt μ
  let η := 2 * Real.sqrt γ + γ
  let lam := (2 : ℝ) ^ (-(P.τ * P.nEmin))
  let ξ := γ + lam + η + 2 * Real.sqrt (2 * η)
  let σ := η + Real.sqrt (2 * η)
  change privacySum (origLaw P rule X1 B S false) ≤ σ / Real.log 2 + (P.mmax : ℝ) * ξ
  by_cases hm : P.mmax = 0
  · exact MayersUSQC.theorem_1_mmax_zero N P hδ hpT hpT1 hε hτ rule X1 B hB hdet S hm
  · have hpos : 0 < P.mmax := Nat.pos_of_ne_zero hm
    obtain ⟨hp, hlen, hprob⟩ :=
      MayersUSQC.theorem_1_core_pos N P hδ hpT hpT1 hε hτ rule X1 B hB hdet S hpos
    have hγpos : 0 < γ := by
      dsimp [γ, μ, fictiveMu]
      exact Real.sqrt_pos.mpr (Real.exp_pos _)
    have hηpos : 0 < η := by
      dsimp [η]
      positivity
    have hσpos : 0 < σ := by
      dsimp [σ]
      positivity
    have hξpos : 0 < ξ := by
      dsimp [ξ, lam]
      have hlampos : (0 : ℝ) < (2 : ℝ) ^ (-(P.τ * P.nEmin)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      positivity
    have hnull : ∀ v : OrigView N rule J,
        ¬ (fun v : OrigView N rule J => Valid P rule X1 v.1.1) v → finalLen P rule X1 v = 0 := by
      intro v hv
      simp [finalLen, hv]
    have hres := MayersUSQC.lemma_1 (V := OrigView N rule J) (m := finalLen P rule X1)
      (origLaw P rule X1 B S false) hp (fun v : OrigView N rule J => Valid P rule X1 v.1.1)
      hnull σ ξ P.mmax hσpos hξpos hpos hlen hprob
    simpa [add_comm] using hres
