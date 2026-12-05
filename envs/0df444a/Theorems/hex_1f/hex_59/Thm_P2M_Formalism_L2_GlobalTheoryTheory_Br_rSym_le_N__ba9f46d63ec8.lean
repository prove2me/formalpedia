-- Prove2me | Theorems.hex_1f.hex_59.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Br_rSym_le_N__ba9f46d63ec8
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_Br_rSym_le_N__ba9f46d63ec8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:04:34.584476+00:00
-- url     : https://prove2.me/theorems/1f59e75f-b8a5-5f3b-b22a-9bbb53154c64
-- title:
--   P2 M Formalism L2 Global Theory Theory Br r Sym le N  ba9f46d63ec8: P2 M Formalism L2 Global Theory Theory Br r Sym le N  ba9f46d63ec8
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Br r Sym le N  ba9f46d63ec8 construction uses the P2 M Formalism L2 Global Theory Theory Br r Sym le N  ba9f46d63ec8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsExtendHolds.lean#L181-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsExtendHolds.lean#L181-L181

import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabFunGen
import Definitions.hex_07.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsExtendHolds
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem P2M_Formalism_L2_GlobalTheoryTheory_Br_rSym_le_N__ba9f46d63ec8 (R : Ranks) : rSym R.k (rSD R) ≤ R.N R.m - 1 := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«Br».«rSym_le_N'» := P2M_Formalism_L2_GlobalTheoryTheory_Br_rSym_le_N__ba9f46d63ec8
