-- Prove2me | solution 1 for GlobalTheory.Proof.lattice_normal_form_coordinates.sum_eN_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T13:34:47.009618+00:00
-- url     : https://prove2.me/submissions/ffea1a81-7d83-4104-b31b-db71d9b0ee92

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.lattice_normal_form_coordinates
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect
variable {F : Type} [Field F] {n c : ℕ}
theorem solution (g : Fin c → F) (l : Fin (n + c)) :
    (∑ i : Fin c, g i • Loc.eN F (n + c) (n + i.1)) l = if h : l.1 < n then 0 else g ⟨l.1 - n, by omega⟩ := by
  classical
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Loc.eN]
  by_cases h : l.1 < n
  · rw [dif_pos h]
    rw [Finset.sum_eq_zero]
    · intro i _
      have hne : l.1 ≠ n + i.1 := by omega
      rw [if_neg hne, mul_zero]
  · rw [dif_neg h]
    rw [Finset.sum_eq_single (⟨l.1 - n, by omega⟩ : Fin c)]
    · have key : n + (⟨l.1 - n, by omega⟩ : Fin c).1 = l.1 := by
        show n + (l.1 - n) = l.1
        omega
      rw [if_pos key.symm, mul_one]
    · intro b _ hb
      have hb' : b.1 ≠ l.1 - n := fun he => hb (Fin.ext he)
      have hne : l.1 ≠ n + b.1 := by omega
      rw [if_neg hne, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
