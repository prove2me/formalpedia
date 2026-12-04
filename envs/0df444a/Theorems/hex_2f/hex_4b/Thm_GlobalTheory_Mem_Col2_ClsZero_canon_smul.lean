-- Prove2me | Theorems.hex_2f.hex_4b.Thm_GlobalTheory_Mem_Col2_ClsZero_canon_smul
-- name    : GlobalTheory.Mem.Col2.ClsZero.canon_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:07:00.935484+00:00
-- url     : https://prove2.me/theorems/2f4bcaae-9958-524f-b46e-f1b0f33a98fb
-- title:
--   Cls Zero: canon smul
-- statement:
--   The Cls Zero construction uses the canon smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroClassesBijectiveSameDeco.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroClassesBijectiveSameDeco.lean#L21-L34

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ClsZero
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} (Λ : LevFam X.E X.K n SG)

theorem GlobalTheory.Mem.Col2.ClsZero.canon_smul (γ : UF X.E n) (k : Λ.grp) (d : DecoSet X.E n ST SG) :
    canon Λ (((γ, (k.1 : GLG X.E n SG)) : UF X.E n × GLG X.E n SG) • d) = canon Λ d := by sorry
