-- Prove2me | Theorems.hex_2e.hex_f1.Thm_GlobalTheory_ValCmp_cofAct_initMinor
-- name    : GlobalTheory.ValCmp.cofAct_initMinor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T12:32:32.829234+00:00
-- url     : https://prove2.me/theorems/2ef18276-44f7-57ef-9262-08e02613f72a
-- title:
--   Val Cmp: cof Act init Minor
-- statement:
--   The Val Cmp construction uses the cof Act init Minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GenMDetNeZeroOfNontrivial.lean#L94-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GenMDetNeZeroOfNontrivial.lean#L94-L109

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_6d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PosOkId
import Definitions.hex_4d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenMDetNeZeroOfNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.GO GlobalTheory.ValCmp
open GlobalTheory GlobalTheory.ValCmp

theorem GlobalTheory.ValCmp.cofAct_initMinor : ∀ (R : Type) [CommRing R] [IsDomain R] (n s : ℕ) (hs : s ≤ n), 1 ≤ s → ∀ σ : Equiv.Perm (Fin n), ∃ ε : ℤˣ, cofAct R n (initMinor R (fun a : Fin s => σ (Fin.castLE hs a)) hs) = (ε : ℤ) • ((genM R n).det ^ (s - 1) * initMinor R (fun a : Fin (n - s) => σ (Fin.rev (Fin.castLE (Nat.sub_le n s) a))) (Nat.sub_le n s)) := by sorry
