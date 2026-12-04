-- Prove2me | Theorems.hex_40.hex_ff.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Sp_parMem_unip
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.Sp.parMem_unip
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:01:46.620156+00:00
-- url     : https://prove2.me/theorems/40ff3d12-4c5e-5eb8-a78e-1b07923e7aca
-- title:
--   Sp: par Mem unip
-- statement:
--   The Sp construction uses the par Mem unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/ExtendedCharacterUnit.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/ExtendedCharacterUnit.lean#L29-L40

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_03.hex_df.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix IsDedekindDomain NumberField
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl)
open GlobalTheory.CompanionTheory.Ipf.Val
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open CompanionTheory.D.Upq.DoubleCosetLemmas.Sp
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ)
variable {w}

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.Sp.parMem_unip {r n : ℕ} {N : Matrix (Fin n) (Fin n) F} (h : N * N = 0)
    (h1 : ∀ i j, w (N i j) ≤ 1) (h2 : ∀ i j : Fin n, r ≤ i → (j : ℕ) < r → w (N i j) < 1) :
    ParMem w r (unip N h) := by sorry
