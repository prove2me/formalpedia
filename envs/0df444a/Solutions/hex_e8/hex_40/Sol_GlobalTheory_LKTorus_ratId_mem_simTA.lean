-- Prove2me | solution 1 for GlobalTheory.LKTorus.ratId_mem_simTA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:06:58.876131+00:00
-- url     : https://prove2.me/submissions/148a75f0-715e-4ec3-99a1-c7d081dc31ea

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdFMapAlgebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open GlobalTheory GlobalTheory.LKTorus
variable (L : Type) [Field L] [NumberField L]
namespace GlobalTheory.LKTorus
theorem _root_.solution (c : L →ₐ[ℚ] L) {a : Lˣ} (ha : a ∈ simT ℚ c) : ratId ℚ L a ∈ simTA L c := by
  obtain ⟨t, ht⟩ := ha
  refine ⟨Units.map (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)).toMonoidHom t, ?_⟩
  apply Units.ext
  simp only [Units.val_mul, ratId, conjId, idF, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe,
    RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  simp only [inclE, sigR, Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    Algebra.TensorProduct.includeRight_apply]
  rw [ht, Algebra.algebraMap_eq_smul_one (A := L), Algebra.algebraMap_eq_smul_one (A := FiniteAdeleRing (𝓞 ℚ) ℚ),
    TensorProduct.smul_tmul]
end GlobalTheory.LKTorus
