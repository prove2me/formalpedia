-- Prove2me | Theorems.hex_17.hex_f2.Thm_Formalism_L2_Col_nfAll_blockAct
-- name    : Formalism.L2.Col.nfAll_blockAct
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:41:51.389292+00:00
-- url     : https://prove2.me/theorems/17f2f68b-65c0-5d93-b4fd-73de32e25cb7
-- title:
--   Col: nf All block Act
-- statement:
--   The Col construction uses the nf All block Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L628-L646
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L628-L646

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.nfAll_blockAct (lam : ι → DomWeight n) (u : ι → Matrix (Fin n) (Fin n) ℂ) (hu : ∀ τ, u τ * (u τ)ᴴ = 1)
    (p q : MvPolynomial (ι × Fin n × Fin n) ℂ) : nfAll lam (blockAct ℂ u p) (blockAct ℂ u q) = nfAll lam p q := by sorry
