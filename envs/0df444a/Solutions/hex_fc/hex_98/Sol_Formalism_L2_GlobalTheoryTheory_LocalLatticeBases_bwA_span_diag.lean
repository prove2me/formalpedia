-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_span_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:08:03.506082+00:00
-- url     : https://prove2.me/submissions/c877d7e3-7549-4b35-ade4-10e2936c0eaf

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Theorems.hex_55.hex_35.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_diag_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)
variable {K : Type} [Field K] (O : Subring K) {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hν : Antitone ν) (hn0 : 0 < n) (j : Fin r) (p : K) (hpO : p ∈ O) (hp : p ≠ 0)
    (f : MvPolynomial (Fin r × Fin n) K) (hf : f ∈ bwA_span O hn ν) :
    p ^ ν ⟨0, hn0⟩ • Formalism.GradedWeylDivisibility.rowAct K (Matrix.diagonal (Function.update 1 j p⁻¹)) f ∈ bwA_span O hn ν := by
  let Tk : MvPolynomial (Fin r × Fin n) K →ₗ[K] MvPolynomial (Fin r × Fin n) K :=
    (p ^ ν ⟨0, hn0⟩) • (Formalism.GradedWeylDivisibility.rowAct K (Matrix.diagonal (Function.update 1 j p⁻¹))).toLinearMap
  let Mz : MvPolynomial (Fin r × Fin n) ℤ →+ MvPolynomial (Fin r × Fin n) K :=
    (MvPolynomial.map (Int.castRingHom K)).toAddMonoidHom
  let Lz : MvPolynomial (Fin r × Fin n) ℤ →ₗ[ℤ] MvPolynomial (Fin r × Fin n) K :=
    (Tk.toAddMonoidHom.comp Mz).toIntLinearMap
  have hz : Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν ≤ ((bwA_span O hn ν).restrictScalars ℤ).comap Lz := by
    show Submodule.span ℤ _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    show (p ^ ν ⟨0, hn0⟩) • Formalism.GradedWeylDivisibility.rowAct K (Matrix.diagonal (Function.update 1 j p⁻¹))
      (MvPolynomial.map (Int.castRingHom K) (Formalism.GradedWeylDivisibility.applyWord ℤ w (Formalism.GradedWeylDivisibility.hw ℤ hn ν))) ∈ bwA_span O hn ν
    obtain ⟨e, _, heq⟩ := bwA_diag_gen hn ν hν hn0 w j p hp
    rw [heq]
    have hw : Formalism.GradedWeylDivisibility.applyWord ℤ w (Formalism.GradedWeylDivisibility.hw ℤ hn ν) ∈ Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν := by
      unfold Formalism.GradedWeylDivisibility.weyl
      exact Submodule.subset_span ⟨w, rfl⟩
    have hmem : MvPolynomial.map (Int.castRingHom K) (Formalism.GradedWeylDivisibility.applyWord ℤ w (Formalism.GradedWeylDivisibility.hw ℤ hn ν)) ∈ bwA_span O hn ν :=
      Submodule.subset_span ⟨_, hw, rfl⟩
    exact Submodule.smul_mem _ (⟨p ^ (ν ⟨0, hn0⟩ - e), pow_mem hpO _⟩ : O) hmem
  have hO : bwA_span O hn ν ≤ (bwA_span O hn ν).comap (Tk.restrictScalars O) := by
    show Submodule.span O _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    exact hz hg
  exact hO hf
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
