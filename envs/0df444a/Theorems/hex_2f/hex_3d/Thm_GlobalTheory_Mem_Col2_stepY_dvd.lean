-- Prove2me | Theorems.hex_2f.hex_3d.Thm_GlobalTheory_Mem_Col2_stepY_dvd
-- name    : GlobalTheory.Mem.Col2.stepY_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:07:05.398753+00:00
-- url     : https://prove2.me/theorems/2f3d61f7-9b4c-52f6-9816-cd879e347b71
-- title:
--   Col2: step Y dvd
-- statement:
--   The Col2 construction uses the step Y dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L50-L53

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
  (pref : DecoF X.E n ST SG Q → Prop)

theorem GlobalTheory.Mem.Col2.stepY_dvd (hX : X.Ok) (R : Ranks) (hn : n ∈ gamRanks R) (b : β) (p : (stepY ST y β Λ Θ pref).D b) :
    Nat.card (MulAction.stabilizer ((stepY ST y β Λ Θ pref).G b) p) ∣ DGam X.E R := by sorry
