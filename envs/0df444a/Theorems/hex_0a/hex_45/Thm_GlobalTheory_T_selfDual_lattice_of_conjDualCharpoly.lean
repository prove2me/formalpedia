-- Prove2me | Theorems.hex_0a.hex_45.Thm_GlobalTheory_T_selfDual_lattice_of_conjDualCharpoly
-- name    : GlobalTheory.T.selfDual_lattice_of_conjDualCharpoly
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:50:02.053567+00:00
-- url     : https://prove2.me/theorems/0a459e02-dbe7-5c6b-baab-4706b1b17655
-- title:
--   T: self Dual lattice of conj Dual Charpoly
-- statement:
--   The T construction uses the self Dual lattice of conj Dual Charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelfDualLatticeOfConjDualCharpolyStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelfDualLatticeOfConjDualCharpolyStatement.lean#L10-L11

import Mathlib
import Definitions.hex_78.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualLatticeOfConjDualCharpoly
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_86.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualLatticeOfConjDualCharpolyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.selfDual_lattice_of_conjDualCharpoly : ∀ (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i), ValuationStabilityAtRing D.ntw i s → CharDual i s → SelfDual i s := by sorry
