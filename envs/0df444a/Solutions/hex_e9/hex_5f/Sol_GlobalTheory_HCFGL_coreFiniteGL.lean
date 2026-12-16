-- Prove2me | solution 1 for GlobalTheory.HCFGL.coreFiniteGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:07:34.042338+00:00
-- url     : https://prove2.me/submissions/7fff7cf9-096d-4a5a-8b46-e141876c870c

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSingleCharSpanMemStatement
import Definitions.hex_af.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraUniformSmoothingTestFunctionStatement
import Definitions.hex_ba.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspFormsFixedLevelKtypesStatement
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsSpanLevelStatement
import Definitions.hex_e8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFinitenessTotallyComplexGLProof
import Theorems.hex_21.hex_5f.Thm_GlobalTheory_HCFGL_finiteDimensional_single
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot MeasureTheory
open GlobalTheory GlobalTheory.HCFGL
namespace GlobalTheory.HCFGL
theorem _root_.solution : CoreFiniteGL := by
  intro E _ _ _ a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro L hL W hW X hX N
  have hle : Submodule.span ℂ (formsGL E a L W X N) ≤
      hX.toFinset.sup fun χ => Submodule.span ℂ (formsGL E a L W {χ} N) := by
    rw [Submodule.span_le]
    rintro φ ⟨h1, h2, h3, χ, hχ, h4⟩
    have hmem : Submodule.span ℂ (formsGL E a L W {χ} N) ≤
        hX.toFinset.sup fun χ => Submodule.span ℂ (formsGL E a L W {χ} N) :=
      Finset.le_sup (f := fun χ => Submodule.span ℂ (formsGL E a L W {χ} N)) (hX.mem_toFinset.2 hχ)
    exact hmem (Submodule.subset_span ⟨h1, h2, h3, χ, rfl, h4⟩)
  have hs : ∀ χ, FiniteDimensional ℂ (Submodule.span ℂ (formsGL E a L W {χ} N)) := fun χ =>
    finiteDimensional_single E a (fun b hb => ih b hb) L hL W hW χ N
  exact Submodule.finiteDimensional_of_le hle
end GlobalTheory.HCFGL
