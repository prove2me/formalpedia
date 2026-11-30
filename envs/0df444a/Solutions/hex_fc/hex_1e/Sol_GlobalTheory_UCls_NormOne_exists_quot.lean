-- Prove2me | solution 1 for GlobalTheory.UCls.NormOne.exists_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:59:15.440218+00:00
-- url     : https://prove2.me/submissions/a13a14e4-1546-4837-8b69-84c151ffc410

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_04.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleQuadraticExistsUnitEqMulSg
import Theorems.hex_c4.hex_e5.Thm_GlobalTheory_UCls_NormOne_one_tmul_mul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2d.hex_cc.Thm_GlobalTheory_AdIdem_mul_mem_hat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.NormOne
open NumberField IsDedekindDomain GlobalTheory.AdLat
open scoped TensorProduct nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]
namespace GlobalTheory.UCls.NormOne
theorem _root_.solution {z w' : RA F E} {I I' : Ideal (𝓞 E)} {a b : 𝓞 E}
    (hab : Ideal.span {a} * I ≤ Ideal.span {b} * I')
    (hz : ∃ x ∈ I, ∃ e ∈ I, ∃ h ∈ hat1 F (Set.range (algebraMap (𝓞 E) E)),
        z = (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (x : E) +
          (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (e : E) * h)
    (hw : ∀ x ∈ I', w' * (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (x : E) ∈
        hat1 F (Set.range (algebraMap (𝓞 E) E))) :
    ∃ k ∈ hat1 F (Set.range (algebraMap (𝓞 E) E)),
      (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (a : E) * z * w' =
        (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (b : E) * k := by
  obtain ⟨x, hx, e, he, h, hh, rfl⟩ := hz
  have key : ∀ x ∈ I, ∃ x' ∈ I', ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (a : E) : RA F E) * 1 ⊗ₜ[F] (x : E)
      = 1 ⊗ₜ[F] (b : E) * 1 ⊗ₜ[F] (x' : E) := by
    intro x hx
    obtain ⟨x', hx', e⟩ := Ideal.mem_span_singleton_mul.1
      (hab (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hx))
    refine ⟨x', hx', ?_⟩
    rw [← one_tmul_mul, ← one_tmul_mul]
    congr 1
    exact_mod_cast e.symm
  obtain ⟨x', hx', ex⟩ := key x hx
  obtain ⟨e', he', ee⟩ := key e he
  refine ⟨_, add_mem (hw x' hx') (GlobalTheory.AdIdem.mul_mem_hat F E (hw e' he') hh), ?_⟩
  linear_combination w' * ex + w' * h * ee
end GlobalTheory.UCls.NormOne
