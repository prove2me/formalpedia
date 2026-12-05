-- Prove2me | solution 1 for GlobalTheory.LowestKilled.vNormSq_lt_of_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:04:26.422875+00:00
-- url     : https://prove2.me/submissions/896cd9be-7fa7-4193-ad57-c03545fcea1f

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
import Definitions.hex_57.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieAction
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Definitions.hex_58.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VoganNormSqHolomorphicLowestKTypeSubRootLt
import Definitions.hex_71.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKtypeHolomorphicKilledByLoweringRoots
import Definitions.hex_b0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypeKilledByNegativeNoncompactRoots
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_HolDict_Lowering_vNormSq_lt
import Theorems.hex_e9.hex_8b.Thm_GlobalTheory_HolDict_VoganRoot_vNormSq_lowK_sub_root_lt
import Theorems.hex_f3.hex_ac.Thm_GlobalTheory_LowestKilled_vNormSq_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LowestKilled
open Formalism.REAL GlobalTheory.HolDict GlobalTheory.HolDict.Lowering
variable {n : ℕ}
theorem solution (p : ℕ) (s : Bool) (ε : Fin n → Bool) (hε : ∀ a : Fin n, ε a = if (a : ℕ) < p then s else !s)
    (lam μ : Fin n → ℝ) (hlam : StrictAnti lam)
    (hΛ : ∀ i j, i < j → ε i = ε j → Formalism.QuantumDeterminants.lowK ε lam j ≤ Formalism.QuantumDeterminants.lowK ε lam i)
    (hμ : ∀ i j, i < j → ε i = ε j → μ j ≤ μ i)
    (a c : Fin n) (ha : ε a = s) (hc : ε c = !s) (hd : CDom ε (μ + root a c) (Formalism.QuantumDeterminants.lowK ε lam)) :
    vNormSq ε μ < vNormSq ε (Formalism.QuantumDeterminants.lowK ε lam) := by
  let ε' : Fin n → Bool := fun a => decide ((a : ℕ) < p)
  have h : ∀ i j, ε i = ε j ↔ ε' i = ε' j := by
    intro i j
    rw [hε i, hε j]
    by_cases hi : (i : ℕ) < p <;> by_cases hj : (j : ℕ) < p <;> cases s <;> simp [ε', hi, hj]
  rw [vNormSq_congr ε ε' h, vNormSq_congr ε ε' h]
  refine vNormSq_lt p ε' (fun _ => rfl) _ μ (fun i j hij e => hΛ i j hij ((h i j).2 e))
    (fun i j hij e => hμ i j hij ((h i j).2 e)) ?_ a c ?_ ?_ ?_
  · intro a c ha hc
    rw [← vNormSq_congr ε ε' h, ← vNormSq_congr ε ε' h]
    refine GlobalTheory.HolDict.VoganRoot.vNormSq_lowK_sub_root_lt ε hlam ?_
    simp only [ε', decide_eq_true_eq, decide_eq_false_iff_not] at ha hc
    exact Fin.lt_def.mpr (by omega)
  · rw [hε] at ha
    by_cases hi : (a : ℕ) < p <;> cases s <;> simp_all [ε']
  · rw [hε] at hc
    by_cases hi : (c : ℕ) < p <;> cases s <;> simp_all [ε']
  · obtain ⟨co, hco, hd⟩ := hd
    exact ⟨co, fun i j e => ⟨(hco i j e).1, (h i j).1 (hco i j e).2⟩, hd⟩
