-- Prove2me | Theorems.hex_10.hex_17.Thm_GlobalTheory_Mem_Df_disjoint_vGs_Q
-- name    : GlobalTheory.Mem.Df.disjoint_vGs_Q
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:52:24.978038+00:00
-- url     : https://prove2.me/theorems/1017562b-246b-5bfc-bce9-4e1bbeb83ec9
-- title:
--   Df: disjoint v Gs Q
-- statement:
--   The Df construction uses the disjoint v Gs Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTupleUnitaryFormsEquivPeriodRowForms.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTupleUnitaryFormsEquivPeriodRowForms.lean#L66-L67

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_df.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTupleUnitaryFormsEquivPeriodRowForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory.TopStep Formalism.HermitianLatticesTheory
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Df
variable {B : Base} {X : PreX B.toPre} (I : TC B X)

theorem GlobalTheory.Mem.Df.disjoint_vGs_Q (hI : I.Ok) (l : I.Laws) (a : I.ι) : Disjoint (B.primes X).vGs (I.Q a) := by sorry
