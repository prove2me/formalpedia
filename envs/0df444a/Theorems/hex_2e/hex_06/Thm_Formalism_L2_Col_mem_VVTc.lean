-- Prove2me | Theorems.hex_2e.hex_06.Thm_Formalism_L2_Col_mem_VVTc
-- name    : Formalism.L2.Col.mem_VVTc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:02:23.122299+00:00
-- url     : https://prove2.me/theorems/2e060e6a-6f36-5d7e-b456-bb443b90ff4b
-- title:
--   Col: mem VVTc
-- statement:
--   The Col construction uses the mem VVTc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L472-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L472-L481

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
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
variable {X : Fields} {Pr : Primes X}
variable {R : Ranks} (W : Wts X Pr.Word R)

theorem Formalism.L2.Col.mem_VVTc (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) (P : {P // P ∈ Pr.vT u}) :
    P ∈ VVTc W u w ↔ ∃ τ ∈ topsP W u w, pullW τ w = P.1 := by sorry
