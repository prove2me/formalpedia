-- Prove2me | Theorems.hex_34.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Decomp_lamDeg_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Decomp.lamDeg_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:39:37.303561+00:00
-- url     : https://prove2.me/theorems/345979e3-1789-5cd4-a974-57c98e216f3a
-- title:
--   Decomp: lam Deg eq
-- statement:
--   The Decomp construction uses the lam Deg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormDegreeStepZero.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormDegreeStepZero.lean#L16-L25

import Mathlib
import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_8c.hex_07.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FibrePowerMapOfTotalSpacesIsPullback
import Definitions.hex_fe.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CentralizerCmFieldInvolution
import Definitions.hex_96.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormDegreeStepZero
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Decomp

theorem GlobalTheory.CompanionTheory.Ar.Decomp.lamDeg_eq : ∀ (K : Type) [Field K] [NumberField K] (E : HermitianBundle.{0} K) (Ψ : Type) [Fintype Ψ] (j k : ℕ) (A : FlagPair E Ψ (j + 1) (k + 1)) (lam : Ψ → Fin (j + 1 + (k + 1)) → ℝ), A.lamDeg lam = ∑ τ, ((∑ i : Fin j, (lam τ (Fin.castAdd (k + 1) i.castSucc) - lam τ (Fin.castAdd (k + 1) i.succ)) * (-E.normDegree ((A.W τ).F i.succ.castSucc))) + (lam τ (Fin.castAdd (k + 1) (Fin.last j)) - lam τ (Fin.natAdd (j + 1) 0)) * (-E.normDegree (A.W τ).top) + (∑ i : Fin k, (lam τ (Fin.natAdd (j + 1) i.castSucc) - lam τ (Fin.natAdd (j + 1) i.succ)) * (-E.normDegree ((A.S τ).F i.rev.succ.castSucc))) - lam τ (Fin.natAdd (j + 1) 0) * A.flatDeg τ) := by sorry
