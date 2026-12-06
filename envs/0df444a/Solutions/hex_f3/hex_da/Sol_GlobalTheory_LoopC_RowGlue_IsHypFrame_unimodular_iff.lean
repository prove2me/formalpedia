-- Prove2me | solution 1 for GlobalTheory.LoopC.RowGlue.IsHypFrame.unimodular_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:36:40.273508+00:00
-- url     : https://prove2.me/submissions/6cef6a72-5157-4837-abfb-72d263d8d105

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Definitions.hex_83.hex_16.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovol
import Theorems.hex_ac.hex_47.Thm_Formalism_HermitianLatticesTheory_dualBasic
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_f4.hex_4b.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_mem_glue
import Theorems.hex_51.hex_ec.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_mem_glue_of_mid
import Theorems.hex_18.hex_b6.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_mid_mid
import Theorems.hex_a4.hex_82.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_pair_mid
import Theorems.hex_38.hex_29.Thm_GlobalTheory_LoopC_RowGlue_Mid_mid_eq
import Theorems.hex_bc.hex_de.Thm_GlobalTheory_LoopC_RowGlue_StarStable_inv
import Theorems.hex_5b.hex_13.Thm_GlobalTheory_LoopC_RowGlue_StarStable_mem_inv
import Theorems.hex_e0.hex_f5.Thm_GlobalTheory_LoopC_RowGlue_forall_sumS
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
namespace GlobalTheory.LoopC.RowGlue
section Space
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {r : ℕ}
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {e f : Fin r → V}
variable {A B : Fin r → FractionalIdeal (𝓞 K)⁰ K} {L : Submodule (𝓞 K) V}
theorem IsHypFrame.mem_dual_glue (H : IsHypFrame h e f) (hL : ∀ w ∈ L, Mid h e f w) (h0 : ∀ a, B a ≠ 0)
    (hB : ∀ a, StarStable (B a)) (hA : ∀ a, A a = (B a)⁻¹) (v : V) :
    v ∈ dual h (sumS A e ⊔ L ⊔ sumS B f) ↔
      (∀ a, h (f a) v ∈ A a) ∧ (∀ a, h (e a) v ∈ B a) ∧ mid h e f v ∈ dual h L := by
  have hd := (dualBasic (𝓞 K) K V h H.symm star_algebraMap_ringOfIntegers_mem_range).2.2.1
  rw [hd, hd]
  simp only [Submodule.mem_inf, dualBasic_mem_dual, forall_sumS h]
  have k1 : ∀ a x, x ∈ A a ↔ ∀ y ∈ B a, star y * x ∈ (1 : Submodule (𝓞 K) K) := fun a x => by
    rw [hA, (hB a).mem_inv (h0 a)]
  have k2 : ∀ a x, x ∈ B a ↔ ∀ y ∈ A a, star y * x ∈ (1 : Submodule (𝓞 K) K) := fun a x => by
    rw [hA, ← ((hB a).inv (h0 a)).mem_inv (inv_ne_zero (h0 a)), inv_inv]
  have k3 : (∀ y ∈ L, h y (mid h e f v) ∈ (1 : Submodule (𝓞 K) K)) ↔ ∀ y ∈ L, h y v ∈ (1 : Submodule (𝓞 K) K) :=
    forall₂_congr fun y hy => by rw [H.pair_mid (hL y hy)]
  rw [k3, forall_congr' fun a => k1 a (h (f a) v), forall_congr' fun a => k2 a (h (e a) v)]
  tauto
end Space
end GlobalTheory.LoopC.RowGlue
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {r : ℕ}
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {e f : Fin r → V}
variable {A B : Fin r → FractionalIdeal (𝓞 K)⁰ K} {L : Submodule (𝓞 K) V}
theorem solution (H : IsHypFrame h e f) (hL : ∀ w ∈ L, Mid h e f w) (h0 : ∀ a, B a ≠ 0)
    (hB : ∀ a, StarStable (B a)) (hA : ∀ a, A a = (B a)⁻¹) :
    IsUnimodular h (sumS A e ⊔ L ⊔ sumS B f) ↔ ∀ w, Mid h e f w → (w ∈ dual h L ↔ w ∈ L) := by
  constructor
  · intro hu w hw
    rw [← H.mem_glue_of_mid (A := A) (B := B) hL hw, ← hu, H.mem_dual_glue hL h0 hB hA, hw.mid_eq]
    exact ⟨fun a => ⟨fun b => by rw [(hw b).2]; exact (A b).zero_mem,
      fun b => by rw [(hw b).1]; exact (B b).zero_mem, a⟩, fun a => a.2.2⟩
  · intro hu
    ext v
    rw [H.mem_dual_glue hL h0 hB hA, H.mem_glue hL, hu _ (H.mid_mid v)]
