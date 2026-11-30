-- Prove2me | solution 1 for GlobalTheory.FockAlg.MinFirst.hw_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:26:20.324131+00:00
-- url     : https://prove2.me/submissions/2f0af638-8feb-435d-8f21-f87688dbfb55

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_4a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDegreeLeOfHomogeneousFockWeightVector
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_57.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStableStatement
import Definitions.hex_b8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructureStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_43.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmEFormAndDegree
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Theorems.hex_05.hex_18.Thm_GlobalTheory_FockAlg_MinFirst_kStable_sup
import Theorems.hex_96.hex_3f.Thm_GlobalTheory_FockAlg_MinFirst_hw_sup
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.MinFirst
variable {p q : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable {a : Mat p q →ₗ[ℂ] Module.End ℂ V} (ha : IsKLieAct a)
  (hwt : ∀ v, v ∈ ⨆ μ : Ix p q → ℚ, wtSub a μ)
include ha hwt
namespace GlobalTheory.FockAlg.MinFirst
theorem _root_.solution {μ : Ix p q → ℚ} (T : Submodule ℂ V) (S : Set V)
    (hS : ∀ x ∈ S, ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ KStable a U ∧
      (∀ y ∈ U, y ∈ hwSub a μ → y ∈ T) ∧ x ∈ U) {v : V} (hv : v ∈ Submodule.span ℂ S)
    (h : v ∈ hwSub a μ) : v ∈ T := by
  suffices ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ KStable a U ∧
      (∀ y ∈ U, y ∈ hwSub a μ → y ∈ T) ∧ v ∈ U by
    obtain ⟨U, -, -, h1, h2⟩ := this
    exact h1 v h2 h
  clear h
  induction hv using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero =>
    refine ⟨⊥, inferInstance, fun X _ w hw => ?_, fun y hy _ => ?_, Submodule.zero_mem _⟩
    · rw [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero]
    · rw [Submodule.mem_bot] at hy; rw [hy]; exact T.zero_mem
  | add x y _ _ hx hy =>
    obtain ⟨U, fU, sU, tU, hx⟩ := hx
    obtain ⟨W, fW, sW, tW, hy⟩ := hy
    refine ⟨U ⊔ W, inferInstance, kStable_sup sU sW, fun v hv h => ?_, Submodule.add_mem_sup hx hy⟩
    obtain ⟨y, hy, z, hz, h1, h2, rfl⟩ := hw_sup ha hwt fW sU sW hv h
    exact T.add_mem (tU y hy h1) (tW z hz h2)
  | smul c x _ hx =>
    obtain ⟨U, fU, sU, tU, hx⟩ := hx
    exact ⟨U, fU, sU, tU, U.smul_mem c hx⟩
end GlobalTheory.FockAlg.MinFirst
