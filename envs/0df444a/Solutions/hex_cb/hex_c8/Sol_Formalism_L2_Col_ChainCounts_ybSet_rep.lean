-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.ybSet_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:04:04.769953+00:00
-- url     : https://prove2.me/submissions/891ef785-d87f-41c4-9ff2-0a5b5c3baeca

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_66.hex_ed.Thm_Formalism_L2_Col_ChainCounts_natCast_smul_mem
import Theorems.hex_c1.hex_2a.Thm_Formalism_L2_Col_ChainCounts_memA_iff
import Theorems.hex_ac.hex_00.Thm_Formalism_L2_Col_ChainCounts_memB_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution (hQ : QE sel (mu : Chr X.F X.E X.K) = ∅) {n : ℕ} (N : Submodule (𝓞 X.E) (Sp X.E n)) {Y : Set (Sp X.E n)}
    (hY : Y ∈ ybSet sel mu cst N) :
    (∀ P : rowSG Pr sel mu, ((qOf P.1 : ℕ) : X.E) • repY Y ∈ localization₂ P.1.asIdeal N) ∧
      Y = {z | z - repY Y ∈ locLat (rowSG Pr sel mu) N (fun P => if P.1 ∈ Pr.vGs then 0 else (cst.M : ℤ))} := by
  obtain ⟨y, hy, rfl⟩ := hY
  set A := locLat (rowSG Pr sel mu) N (fun P => if P.1 ∈ Pr.vGs then 0 else (cst.M : ℤ)) with hA
  have hyY : y ∈ {z | z - y ∈ A} := by
    show y - y ∈ A
    rw [sub_self]
    exact zero_mem _
  have hr : repY {z | z - y ∈ A} ∈ {z | z - y ∈ A} := by
    unfold repY
    exact Classical.epsilon_spec ⟨y, hyY⟩
  have hr' : repY {z | z - y ∈ A} - y ∈ A := hr
  refine ⟨fun P => ?_, ?_⟩
  · have e1 : ((qOf P.1 : ℕ) : X.E) • repY {z | z - y ∈ A} =
        ((qOf P.1 : ℕ) : X.E) • y + ((qOf P.1 : ℕ) : X.E) • (repY {z | z - y ∈ A} - y) := by
      rw [← smul_add, add_sub_cancel]
    rw [e1]
    exact add_mem ((memB_iff sel mu cst hQ N y).1 hy P)
      (natCast_smul_mem _ _ ((memA_iff sel mu cst hQ N _).1 hr' P))
  · ext z
    show z - y ∈ A ↔ z - repY {z | z - y ∈ A} ∈ A
    constructor
    · intro hz
      have : z - repY {z | z - y ∈ A} = (z - y) - (repY {z | z - y ∈ A} - y) := by abel
      rw [this]
      exact sub_mem hz hr'
    · intro hz
      have : z - y = (z - repY {z | z - y ∈ A}) + (repY {z | z - y ∈ A} - y) := by abel
      rw [this]
      exact add_mem hz hr'
end Formalism.L2.Col.ChainCounts
