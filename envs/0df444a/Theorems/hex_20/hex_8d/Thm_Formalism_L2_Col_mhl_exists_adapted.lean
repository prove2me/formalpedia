-- Prove2me | Theorems.hex_20.hex_8d.Thm_Formalism_L2_Col_mhl_exists_adapted
-- name    : Formalism.L2.Col.mhl_exists_adapted
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:04:48.302411+00:00
-- url     : https://prove2.me/theorems/208d8877-caa4-5944-a5e1-9030276bbb61
-- title:
--   Col: mhl exists adapted
-- statement:
--   The Col construction uses the mhl exists adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L580-L642
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeLoc.lean#L580-L642

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)

theorem Formalism.L2.Col.mhl_exists_adapted {K : Type} [Field K] {n k : ℕ} (hk : k ≤ n) (ψ : (Fin n → K) →ₗ[K] (Fin k → K))
    (hψ : Function.Surjective ψ) :
    ∃ G : GL (Fin n) K, ∀ (w : Fin n → K) (i : Fin k),
      ((G : Matrix (Fin n) (Fin n) K) *ᵥ w) ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = ψ w i := by sorry
