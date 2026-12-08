-- Prove2me | solution 1 for Formalism.L2.Col.pc_G_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:30:54.624081+00:00
-- url     : https://prove2.me/submissions/ae2d40f7-9222-46d2-9815-42fb5e068176

import Definitions.hex_6c.hex_81.Def_Formalism_LocalToGlobal_Columns_RefXi1Above
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) {i j : Fin 2} (hij : i ≠ j) {w : HeightOneSpectrum (𝓞 X.E)} (hw : w ∈ Pr.vG i) :
    ((Pr.g j : ℕ) : 𝓞 X.E) ∉ w.asIdeal := by
  intro h
  have h1 : ((Pr.g i : ℕ) : 𝓞 X.E) ∈ w.asIdeal := by
    rw [← ciQOf_eq hPr hw]
    exact ciQ_mem w
  have hne : Pr.g i ≠ Pr.g j := by
    intro e
    apply hPr.g_ne
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact e | exact e.symm
  have hc : Nat.Coprime (Pr.g i) (Pr.g j) := (Nat.coprime_primes (hPr.g_prime i) (hPr.g_prime j)).2 hne
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hc)
  have h2 : ((a : ℤ) : 𝓞 X.E) * ((Pr.g i : ℕ) : 𝓞 X.E) + ((b : ℤ) : 𝓞 X.E) * ((Pr.g j : ℕ) : 𝓞 X.E) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 X.E) hab
    push_cast at this
    exact this
  exact one_notMem w (h2 ▸ add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h))
end Formalism.L2.Col
