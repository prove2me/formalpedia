-- Prove2me | solution 1 for GlobalTheory.T.exists_unitary_extension_of_cmType_family
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:59:37.145475+00:00
-- url     : https://prove2.me/submissions/4e05f424-3c31-480b-a5b2-96ad201208d3

import Mathlib
import Definitions.hex_1d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryExtensionOfCmTypeFamily
import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryExtensionOfCmTypeFamilyStatement
import Theorems.hex_ef.hex_86.Thm_GlobalTheory_cmType_family_extend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (ι : Type) [Fintype ι] (K : Type) [Field K]
    (emb : ι → L →+* K), GlobalTheory.AlgWtF.CMDist emb → ∀ g : ι → GL (Fin n) K, ∃ B : (L →+* K) → GL (Fin n) K,
    (∀ σ : L →+* K, ((B (σ.comp (IsCMField.complexConj L : L →+* L)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        Matrix.transpose (((B σ)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) ∧ ∀ τ, B (emb τ) = g τ := by
  first | exact @GlobalTheory.cmType_family_extend | exact GlobalTheory.cmType_family_extend | (intros; apply GlobalTheory.cmType_family_extend <;> assumption)
