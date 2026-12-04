-- Prove2me | Theorems.hex_11.hex_fb.Thm_Formalism_L2_Col_ocbNe_one
-- name    : Formalism.L2.Col.ocbNe_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:12:00.745493+00:00
-- url     : https://prove2.me/theorems/11fbf41d-6e48-5788-97e7-29cb16b78ae5
-- title:
--   Col: ocb Ne one
-- statement:
--   The Col construction uses the ocb Ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneB.lean#L66-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneB.lean#L66-L79

import Definitions.hex_e9.hex_9b.Def_Formalism_LocalToGlobal_Columns_ChainOne
import Definitions.hex_7d.hex_fd.Def_Formalism_LocalToGlobal_Columns_ChainInstS
import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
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

theorem Formalism.L2.Col.ocbNe_one {k : Type} [Field k] [Fintype k] (ψ₀ : AddChar k ℂ) (χ : ℕ → kˣ →* ℂˣ) (k₀ m t j n' c n : ℕ) :
    ocbNe ψ₀ χ k₀ m t j n' c n 1 ↔
      ∃ xj : (Fin n' → k) →ₗ[k] (Fin n → k),
        Loc.E1 (n' := n') (c' := c + 1) (n := n) (c := c) (fun u => ψ₀ u) Finset.univ 1 (ocbPhiS ψ₀ χ k₀ m t j n' c n) xj ≠ 0 := by sorry
