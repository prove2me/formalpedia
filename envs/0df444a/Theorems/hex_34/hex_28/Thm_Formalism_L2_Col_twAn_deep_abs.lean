-- Prove2me | Theorems.hex_34.hex_28.Thm_Formalism_L2_Col_twAn_deep_abs
-- name    : Formalism.L2.Col.twAn_deep_abs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:19:06.672672+00:00
-- url     : https://prove2.me/theorems/3428d5b5-450d-5870-8eb3-0d3f27434678
-- title:
--   Col: tw An deep abs
-- statement:
--   The Col construction uses the tw An deep abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L370-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L370-L400

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [CharZero E] [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.Col.twAn_deep_abs {q : ℕ} (hq : (q : E) ≠ 0) (hqK : (q : K) ≠ 0) (G : (ι → E) → K) {A0 B0 : ℕ}
    (hvan : ∀ A, A0 ≤ A → ∀ k : ι → ℕ, (∃ f, ¬ q ∣ k f) → G (fun f => twAnPhi q (A + 1) (k f)) = 0)
    (hinv : ∀ A B, B0 ≤ B → ∀ a b : ι → ℕ, G (fun f => twAnPhi q A (a f + q ^ (A + B) * b f)) = G (fun f => twAnPhi q A (a f)))
    {A B A' B' : ℕ} (hA : A0 ≤ A) (hB : B0 ≤ B) (hAA : A ≤ A') (hBB : B ≤ B') :
    (((q : K) ^ B')⁻¹) ^ Fintype.card ι * ∑ t ∈ Fintype.piFinset (fun _ : ι => LocE.valsQ E q A' B'), G t =
      (((q : K) ^ B)⁻¹) ^ Fintype.card ι * ∑ t ∈ Fintype.piFinset (fun _ : ι => LocE.valsQ E q A B), G t := by sorry
