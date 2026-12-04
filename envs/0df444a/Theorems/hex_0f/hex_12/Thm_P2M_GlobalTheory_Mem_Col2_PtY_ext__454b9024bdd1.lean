-- Prove2me | Theorems.hex_0f.hex_12.Thm_P2M_GlobalTheory_Mem_Col2_PtY_ext__454b9024bdd1
-- name    : P2M_GlobalTheory_Mem_Col2_PtY_ext__454b9024bdd1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:34:28.340951+00:00
-- url     : https://prove2.me/theorems/0f12332d-007a-5d3f-9be8-5a16656e8e6f
-- title:
--   P2 M Global Theory Mem Col2 Pt Y ext  454b9024bdd1: P2 M Global Theory Mem Col2 Pt Y ext  454b9024bdd1
-- statement:
--   The P2 M Global Theory Mem Col2 Pt Y ext  454b9024bdd1 construction uses the P2 M Global Theory Mem Col2 Pt Y ext  454b9024bdd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L164-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L164-L165

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q)
  (pref : DecoF X.E n ST SG Q → Prop) (T : ℕ)

theorem P2M_GlobalTheory_Mem_Col2_PtY_ext__454b9024bdd1 {y : Ys X n} {p p' : PtY ST SG Q y} (h1 : p.1.1.deco = p'.1.1.deco) (h2 : p.1.1.1.2 = p'.1.1.1.2)
    (h3 : p.1.2 = p'.1.2) : p = p' := by sorry

alias «GlobalTheory».«Mem».«Col2».«PtY».«ext'» := P2M_GlobalTheory_Mem_Col2_PtY_ext__454b9024bdd1
