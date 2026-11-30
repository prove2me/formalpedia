-- Prove2me | solution 1 for GlobalTheory.TorsionMatrix.exists_padic_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:28:13.305944+00:00
-- url     : https://prove2.me/submissions/9101c6e5-e451-49e9-a9ed-955672afbcae

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_da.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TateBasisMatrix
import Definitions.hex_94.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormCardQuotientSpan
import Definitions.hex_a6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MatrixPolynomialDetNormFixedPoints
import Theorems.hex_a7.hex_76.Thm_GlobalTheory_TorsionMatrix_exists_tower
import Theorems.hex_0c.hex_75.Thm_GlobalTheory_TorsionMatrix_det_eq_det
import Theorems.hex_85.hex_fa.Thm_GlobalTheory_TorsionMatrix_norm_det_eq
import Theorems.hex_83.hex_1c.Thm_GlobalTheory_tate_basis_matrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.TorsionMatrix
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.TorsionMatrix
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (Q : Type) [AddCommGroup Q] (s : Module.End ℤ Q), (∀ j : ℕ, Nat.card {x : Q // l ^ j • x = 0} = l ^ (m * j)) → ∃ U : Matrix (Fin m) (Fin m) ℤ_[l], (∀ F : Polynomial ℤ, Finite {x : Q // Polynomial.aeval s F x = 0} → ‖(Polynomial.aeval U F).det‖ = ‖((Nat.card {x : Q // Polynomial.aeval s F x = 0} : ℕ) : ℚ_[l])‖) ∧ (∀ F : Polynomial ℤ, Polynomial.aeval U F = 0 → ∀ (j : ℕ) (x : Q), l ^ j • x = 0 → Polynomial.aeval s F x = 0) ∧ ∀ (j : ℕ) (pt : Fin m → Q) (Mat : Matrix (Fin m) (Fin m) (ZMod (l ^ j))), (∀ i, l ^ j • pt i = 0) → (∀ y : Q, l ^ j • y = 0 → ∃! c : Fin m → ZMod (l ^ j), ∑ i, (c i).val • pt i = y) → (∀ i, s (pt i) = ∑ i', (Mat i' i).val • pt i') → PadicInt.toZModPow j U.det = Mat.det := by
  intro l hl m Q _ s h
  obtain ⟨τ, h1, h2, h3⟩ := exists_tower l m Q h
  obtain ⟨hb0, ρ0, hρ0⟩ := GlobalTheory.tate_basis_matrix l (Fin m) Q τ h1 h2 h3
  have hb : ∀ n (x : Q), (l ^ (n + 1)) • x = 0 →
      ∃! t : Fin m → ZMod (l ^ (n + 1)), ∑ j, (t j).val • τ j n = x := by
    intro n x hx
    simpa only [eq_comm] using hb0 n x hx
  let ρ : Module.End ℤ Q →+* Matrix (Fin m) (Fin m) ℤ_[l] :=
    ρ0.comp (addMonoidEndRingEquivInt Q).symm.toRingHom
  have hρ : ∀ (f : Module.End ℤ Q) j n,
      f (τ j n) = ∑ k, (PadicInt.toZModPow (n + 1) (ρ f k j)).val • τ k n :=
    fun f j n => hρ0 ((addMonoidEndRingEquivInt Q).symm f) j n
  have hF : ∀ F : Polynomial ℤ, Polynomial.aeval (ρ s) F = ρ (Polynomial.aeval s F) :=
    fun F => Polynomial.aeval_algHom_apply ρ.toIntAlgHom s F
  refine ⟨ρ s, fun F hfin => ?_, fun F h0 j x hx => ?_, fun j pt Mat hpt hbp hs => ?_⟩
  · rw [hF]
    have : Finite (Polynomial.aeval s F).toAddMonoidHom.ker := hfin
    exact norm_det_eq l τ h1 hb (Polynomial.aeval s F).toAddMonoidHom _ (hρ _)
  · obtain ⟨t, ht, -⟩ := hb j x (by rw [pow_succ', mul_smul, hx, smul_zero])
    rw [← ht, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_nsmul, hρ, ← hF, h0]
    simp
  · cases j with
    | zero =>
      have : Subsingleton (ZMod (l ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero l)
      exact Subsingleton.elim _ _
    | succ n =>
      rw [RingHom.map_det]
      exact det_eq_det s.toAddMonoidHom (fun i => h1 i n) hpt (hb n) hbp _ _
        (fun j => hρ s j n) hs
end GlobalTheory.TorsionMatrix
