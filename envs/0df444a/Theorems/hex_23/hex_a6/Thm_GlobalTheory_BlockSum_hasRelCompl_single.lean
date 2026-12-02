-- Prove2me | Theorems.hex_23.hex_a6.Thm_GlobalTheory_BlockSum_hasRelCompl_single
-- name    : GlobalTheory.BlockSum.hasRelCompl_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:33:48.94084+00:00
-- url     : https://prove2.me/theorems/23a6e8e9-d8c9-5069-be91-3f041c43db31
-- title:
--   Block Sum: has Rel Compl single
-- statement:
--   The Block Sum construction uses the has Rel Compl single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsStableComplActK.lean#L106-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsStableComplActK.lean#L106-L147

import Mathlib
import Definitions.hex_04.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLStable
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Definitions.hex_f3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestricStatement
import Definitions.hex_07.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplementedSup
import Definitions.hex_4e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStableComplActK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual GlobalTheory.Pass.LocDual.OneX
open GlobalTheory GlobalTheory.BlockSum
variable {K : Type} [Field K] {Γ : Type} {ι : Type} [DecidableEq ι]
  {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.BlockSum.hasRelCompl_single (ρ : Γ → ι → Matrix n n K) (b : ι) (hb : BlockHasCompl ρ b) :
    HasRelCompl (blockAct ρ) (blockSub ({b} : Set ι) : Submodule K (ι → n → K)) := by sorry
