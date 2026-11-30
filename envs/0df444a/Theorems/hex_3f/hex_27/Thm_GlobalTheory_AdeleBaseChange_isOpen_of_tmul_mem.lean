-- Prove2me | Theorems.hex_3f.hex_27.Thm_GlobalTheory_AdeleBaseChange_isOpen_of_tmul_mem
-- name    : GlobalTheory.AdeleBaseChange.isOpen_of_tmul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:50:04.449744+00:00
-- url     : https://prove2.me/theorems/3f27dd88-d1d3-5e76-99ae-d5767266f04d
-- title:
--   Adele Base Change: is Open of tmul mem
-- statement:
--   The Adele Base Change construction uses the is Open of tmul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalOrderFiniteAdeles.lean#L12-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalOrderFiniteAdeles.lean#L12-L44

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_58.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalOrderFiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open GlobalTheory GlobalTheory.AdeleBaseChange

theorem GlobalTheory.AdeleBaseChange.isOpen_of_tmul_mem (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (S : AddSubgroup (Af F ⊗[F] E))
    (hS : ∀ a : Af F, (∀ v, a v ∈ v.adicCompletionIntegers F) → ∀ x : 𝓞 E, a ⊗ₜ[F] (x : E) ∈ S) :
    IsOpen (S : Set (Af F ⊗[F] E)) := by sorry
