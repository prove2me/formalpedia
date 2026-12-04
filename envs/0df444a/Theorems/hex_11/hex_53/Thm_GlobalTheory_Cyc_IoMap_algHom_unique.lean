-- Prove2me | Theorems.hex_11.hex_53.Thm_GlobalTheory_Cyc_IoMap_algHom_unique
-- name    : GlobalTheory.Cyc.IoMap.algHom_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:19:41.631574+00:00
-- url     : https://prove2.me/theorems/11530de6-0662-5cf3-8ed1-91fe23e6f7e2
-- title:
--   Io Map: alg Hom unique
-- statement:
--   The Io Map construction uses the alg Hom unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffTeichSub.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffTeichSub.lean#L26-L36

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTeichSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.IoMap
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem GlobalTheory.Cyc.IoMap.algHom_unique (f g : R⟦X⟧ →ₐ[R] A) (h : f X = g X)
    (hs : ∀ x : A, (∀ n, f X ^ n ∣ x) → x = 0) : f = g := by sorry
