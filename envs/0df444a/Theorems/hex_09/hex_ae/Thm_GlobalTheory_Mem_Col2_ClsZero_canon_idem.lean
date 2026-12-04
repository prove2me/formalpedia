-- Prove2me | Theorems.hex_09.hex_ae.Thm_GlobalTheory_Mem_Col2_ClsZero_canon_idem
-- name    : GlobalTheory.Mem.Col2.ClsZero.canon_idem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:19:38.653485+00:00
-- url     : https://prove2.me/theorems/09ae434d-1543-5da8-b75a-126192ef0860
-- title:
--   Cls Zero: canon idem
-- statement:
--   The Cls Zero construction uses the canon idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroClassesBijectiveSameDeco.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroClassesBijectiveSameDeco.lean#L36-L39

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

theorem GlobalTheory.Mem.Col2.ClsZero.canon_idem (d : DecoSet X.E n ST SG) : canon Λ (canon Λ d) = canon Λ d := by sorry
