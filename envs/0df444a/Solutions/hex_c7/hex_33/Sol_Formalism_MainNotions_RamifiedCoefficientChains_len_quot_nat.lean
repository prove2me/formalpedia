-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.len_quot_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:04:48.356405+00:00
-- url     : https://prove2.me/submissions/dd93602c-19b9-4d5f-a063-bd23f1916205

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Theorems.hex_b7.hex_92.Thm_Formalism_WachCohomologyFacts_PLenBound_length_quot_pow_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution [IsDiscreteValuationRing O] (a : O) (ha : a ≠ 0) :
    ∃ k : ℕ, Module.length O (O ⧸ Ideal.span {a}) = k := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha hϖ
  have h1 : Ideal.span {a} = Ideal.span {ϖ ^ e} := Ideal.span_singleton_eq_span_singleton.2 he
  have h2 := Formalism.WachCohomologyFacts.PLenBound.length_quot_pow_le ϖ e
  have h3 : IsSimpleModule O (O ⧸ Ideal.span {ϖ}) := by
    rw [isSimpleModule_iff_isCoatom, ← hϖ.maximalIdeal_eq]
    exact (IsLocalRing.maximalIdeal.isMaximal O).out
  rw [Module.length_eq_one (R := O) (M := O ⧸ Ideal.span {ϖ}), mul_one, ← h1] at h2
  have h4 : Module.length O (O ⧸ Ideal.span {a}) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top e) h2
  exact ⟨_, (ENat.natCast_toNat h4).symm⟩
end Formalism.MainNotions.RamifiedCoefficientChains
