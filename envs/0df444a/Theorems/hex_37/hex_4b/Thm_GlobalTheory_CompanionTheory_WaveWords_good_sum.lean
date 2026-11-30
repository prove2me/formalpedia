-- Prove2me | Theorems.hex_37.hex_4b.Thm_GlobalTheory_CompanionTheory_WaveWords_good_sum
-- name    : GlobalTheory.CompanionTheory.WaveWords.good_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:22:27.945224+00:00
-- url     : https://prove2.me/theorems/374bc92e-63f5-54da-9064-045800c136aa
-- title:
--   Wave Words: good sum
-- statement:
--   The Wave Words construction uses the good sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZOpMemCE.lean#L89-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZOpMemCE.lean#L89-L96

import Mathlib
import Definitions.hex_c5.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_GelfandEvenSmoothness_GelfEven
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpMemCE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveWords
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open PositivityTheory.RgBcC.Mult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveWords.good_sum {ι : Type} (s : Finset ι) (T : ι → (Mat n → V) → (Mat n → V))
    (h : ∀ i, Good (T i)) : Good (fun f => ∑ i ∈ s, T i f) := by sorry
