-- Prove2me | Theorems.hex_3c.hex_d7.Thm_GlobalTheory_CompanionTheory_GlFrob_embedding_of_exponent
-- name    : GlobalTheory.CompanionTheory.GlFrob.embedding_of_exponent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:58:13.723934+00:00
-- url     : https://prove2.me/theorems/3cd76118-1503-5ebf-a6bf-9371696d693c
-- title:
--   Gl Frob: embedding of exponent
-- statement:
--   The Gl Frob construction uses the embedding of exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EmbeddingOfExponent.lean#L15-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EmbeddingOfExponent.lean#L15-L66

import Mathlib
import Definitions.hex_6b.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_SatakeSocle_SocleOne
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_ba.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportOfExponentOfCasselman
import Definitions.hex_63.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisTer
import Definitions.hex_0a.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEmbLeviProjMemKm
import Definitions.hex_59.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusReciprocityNonzero
import Definitions.hex_b6.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbeddingOfExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlFrob
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.GlFrob.embedding_of_exponent : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k] (n : ℕ) (hd1 : ∑ _a : Fin n, 1 = n) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → IsAdmissible π → π.IsIrreducible → ∀ (ξ : Fin n → kˣ →* ℂˣ) (hξ : ∀ a, IsSmoothChar (ξ a)) (hd : ∑ a, (IrrGL.ofChar (ξ a) (hξ a)).1 = n), (∃ v : Jacquet π (unipRad k (stdBlocks (fun _ : Fin n => 1) hd1)), v ≠ 0 ∧ ∀ t : Levi k (fun _ : Fin n => Fin 1), v ∈ Module.End.maxGenEigenspace (jac (stdBlocks (fun _ : Fin n => 1) hd1) π t) (PositivityTheory.Lbc.torusChar ξ t)) → ∃ f : π.IntertwiningMap (prodIrr (fun a => IrrGL.ofChar (ξ a) (hξ a)) hd), Function.Injective f := by sorry
