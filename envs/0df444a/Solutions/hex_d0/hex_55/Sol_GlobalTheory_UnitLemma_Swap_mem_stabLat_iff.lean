-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.mem_stabLat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:09:08.658279+00:00
-- url     : https://prove2.me/submissions/3e3af6bc-547f-44ff-b51e-de9d8e9e321e

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {O : Type} [CommRing O] {A A' : Type} [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A']
namespace GlobalTheory.UnitLemma.Swap
theorem _root_.solution (t : Aˣ) (L : Submodule O A) : t ∈ stabLat O L ↔ L = mulLat O (t : A) L := by
  change (∀ y, y ∈ L ↔ (t : A) * y ∈ L) ↔ _
  constructor
  · intro h
    ext y
    constructor
    · intro hy
      refine Submodule.mem_map.2 ⟨((t⁻¹ : Aˣ) : A) * y, (h _).2 ?_, ?_⟩
      · simpa using hy
      · simp
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
      exact (h z).1 hz
  · intro h y
    constructor
    · intro hy
      rw [h]
      exact Submodule.mem_map.2 ⟨y, hy, rfl⟩
    · intro hy
      rw [h] at hy
      obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.1 hy
      have hzy' : (t : A) * z = (t : A) * y := hzy
      have hz' : z = y := by
        have := congrArg (fun w => ((t⁻¹ : Aˣ) : A) * w) hzy'
        simpa using this
      exact hz' ▸ hz
end GlobalTheory.UnitLemma.Swap
