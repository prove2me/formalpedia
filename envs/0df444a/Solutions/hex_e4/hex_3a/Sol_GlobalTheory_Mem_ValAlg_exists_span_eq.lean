-- Prove2me | solution 1 for GlobalTheory.Mem.ValAlg.exists_span_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:48:01.963127+00:00
-- url     : https://prove2.me/submissions/1aa7c587-13bb-479f-8892-fba5ea5e927c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_b8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevelStatement
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr Classical
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ValAlg
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.ValAlg
theorem _root_.solution {v v' : HeightOneSpectrum (𝓞 L)} (h : clsOf v = clsOf v') :
    ∃ a : 𝓞 L, Ideal.span {a} = v.asIdeal * v'.asIdeal ^ (Nat.card (ClassGroup (𝓞 L)) - 1) := by
  have h0 : v.asIdeal * v'.asIdeal ^ (Nat.card (ClassGroup (𝓞 L)) - 1) ∈ nonZeroDivisors (Ideal (𝓞 L)) :=
    mem_nonZeroDivisors_of_ne_zero (mul_ne_zero v.ne_bot (pow_ne_zero _ v'.ne_bot))
  have h1 : ClassGroup.mk0 ⟨_, h0⟩ = clsOf v * clsOf v' ^ (Nat.card (ClassGroup (𝓞 L)) - 1) := by
    unfold clsOf
    rw [← map_pow, ← map_mul]
    rfl
  rw [h, ← pow_succ', Nat.sub_add_cancel Nat.card_pos, pow_card_eq_one', ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨a, ha⟩ := h1
  exact ⟨a, ha.symm⟩
end GlobalTheory.Mem.ValAlg
