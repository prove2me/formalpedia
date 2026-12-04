-- Prove2me | Theorems.hex_29.hex_82.Thm_GlobalTheory_Mem_Col2_dn_ok_of_res
-- name    : GlobalTheory.Mem.Col2.dn_ok_of_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:01:22.575308+00:00
-- url     : https://prove2.me/theorems/29822265-550c-5182-ba89-b3a2c5107d4f
-- title:
--   Col2: dn ok of res
-- statement:
--   The Col2 construction uses the dn ok of res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L259-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L259-L263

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

theorem GlobalTheory.Mem.Col2.dn_ok_of_res {d : Deco X.E n ST SG} (hd : d.Ok) (P : ST) (hP : MoveHyp ST SG P) {g : Sp X.E n → Res P.1}
    (h : ((d.res (Finset.empty_subset _)).dn P g).Ok) : (d.dn P g).Ok := by sorry
