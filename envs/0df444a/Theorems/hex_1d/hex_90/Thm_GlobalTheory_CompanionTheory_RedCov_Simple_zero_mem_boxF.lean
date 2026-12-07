-- Prove2me | Theorems.hex_1d.hex_90.Thm_GlobalTheory_CompanionTheory_RedCov_Simple_zero_mem_boxF
-- name    : GlobalTheory.CompanionTheory.RedCov.Simple.zero_mem_boxF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:26:12.410204+00:00
-- url     : https://prove2.me/theorems/1d90563e-ec22-5283-b71a-dabe457d7317
-- title:
--   Simple: zero mem box F
-- statement:
--   The Simple construction uses the zero mem box F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZeroMemBoxF.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZeroMemBoxF.lean#L20-L21

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.RedCov.Simple.zero_mem_boxF {ρ : ℝ} (hρ : 0 ≤ ρ) : (0 : AF F) ∈ boxF F ρ := by sorry
