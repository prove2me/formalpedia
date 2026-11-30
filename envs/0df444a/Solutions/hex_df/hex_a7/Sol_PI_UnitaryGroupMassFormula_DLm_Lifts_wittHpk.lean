-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.Lifts.wittHpk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:37:01.424736+00:00
-- url     : https://prove2.me/submissions/fe0fec83-6d7b-424e-aebb-23b9e8a2dd96

import Definitions.hex_02.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFramesCut
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_08.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFlWitt
import Theorems.hex_22.hex_9c.Thm_PI_UnitaryGroupMassFormula_DLm_Lifts_FLW_herm_add_l
import Theorems.hex_f2.hex_85.Thm_PI_UnitaryGroupMassFormula_DLm_Lifts_FLW_herm_smul_l
import Theorems.hex_5c.hex_8a.Thm_PI_UnitaryGroupMassFormula_DLm_Lifts_FLW_herm_add_r
import Theorems.hex_27.hex_b7.Thm_PI_UnitaryGroupMassFormula_DLm_Lifts_FLW_herm_smul_r
import Theorems.hex_11.hex_16.Thm_PI_UnitaryGroupMassFormula_DLm_Lifts_FLW_unitary_of_herm
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_ba.hex_ec.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_herm
import Theorems.hex_5c.hex_99.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_sq
import Theorems.hex_4b.hex_0a.Thm_Formalism_QuantumDeterminants_ggHerm_swap
import Theorems.hex_f9.hex_43.Thm_witt_extension_theorem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Lifts
namespace PI.UnitaryGroupMassFormula.DLm.Lifts
theorem _root_.solution (k r : ℕ) {ι : Type} [Fintype ι] (x y : ι → Fin (2 * r + k + 1) → ℂ)
    (hx : LinearIndependent ℂ x) (hy : LinearIndependent ℂ y)
    (hg : ∀ i j, herm (Hpk k r) (x i) (x j) = herm (Hpk k r) (y i) (y j)) :
    ∃ g ∈ B.GV k r, ∀ i, g *ᵥ x i = y i := by
  set H := Hpk k r with hHdef
  have hHh : Hᴴ = H := Formalism.QuantumDeterminants.GBasic.Hpk_herm k r
  have hHH : H * H = 1 := Formalism.QuantumDeterminants.GBasic.Hpk_sq k r
  let Bf : (Fin (2 * r + k + 1) → ℂ) →ₗ⋆[ℂ] (Fin (2 * r + k + 1) → ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun u v => herm H v u)
      (fun u u' v => FLW.herm_add_r H v u u')
      (fun c u v => by rw [FLW.herm_smul_r, smul_eq_mul]; rfl)
      (fun u v v' => FLW.herm_add_l H v v' u)
      (fun c u v => by rw [FLW.herm_smul_l, smul_eq_mul]; rfl)
  have hB : ∀ u v, Bf u v = herm H v u := fun u v => rfl
  have hsym : ∀ a b, star (Bf a b) = Bf b a := by
    intro a b
    rw [hB, hB, ggHerm_swap H hHh a b]
  have hnd : ∀ a, (∀ b, Bf a b = 0) → a = 0 := by
    intro a ha
    have h0 := ha (H *ᵥ a)
    rw [hB] at h0
    simp only [herm, Matrix.mulVec_mulVec, hHH, Matrix.one_mulVec] at h0
    have h1 : ∑ i, Complex.normSq (a i) = 0 := by
      have : (∑ i, Complex.normSq (a i) : ℂ) = star a ⬝ᵥ a := by
        simp [dotProduct, Complex.mul_conj, mul_comm]
      exact_mod_cast this.trans h0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (a j))).1 h1 i (Finset.mem_univ _)
    simpa using this
  let U := Submodule.span ℂ (Set.range x)
  let bU : Module.Basis ι ℂ U := Module.Basis.span hx
  have hbU : ∀ a, (bU a : Fin (2 * r + k + 1) → ℂ) = x a := fun a => by
    show ((Module.Basis.span hx a : U) : Fin (2 * r + k + 1) → ℂ) = x a
    rw [Module.Basis.span_apply]
  let f : U →ₗ[ℂ] (Fin (2 * r + k + 1) → ℂ) := bU.constr ℂ y
  have hf : ∀ a, f (bU a) = y a := fun a => bU.constr_basis ℂ y a
  have hfsum : ∀ u : U, f u = ∑ a, bU.repr u a • y a := by
    intro u
    conv_lhs => rw [← bU.sum_repr u]
    rw [map_sum]; simp only [map_smul, hf]
  have husum : ∀ u : U, (u : Fin (2 * r + k + 1) → ℂ) = ∑ a, bU.repr u a • x a := by
    intro u
    conv_lhs => rw [← bU.sum_repr u]
    rw [Submodule.coe_sum]; simp only [Submodule.coe_smul, hbU]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [hfsum] at hu
    have hc := Fintype.linearIndependent_iff.mp hy _ hu
    have : bU.repr u = 0 := by ext a; simp [hc a]
    simpa using this
  have hsum_l : ∀ (c : ι → ℂ) (v : ι → Fin (2 * r + k + 1) → ℂ) (w : Fin (2 * r + k + 1) → ℂ),
      herm H (∑ a, c a • v a) w = ∑ a, c a * herm H (v a) w := by
    intro c v w
    simp [herm, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  have hsum_r : ∀ (c : ι → ℂ) (v : ι → Fin (2 * r + k + 1) → ℂ) (w : Fin (2 * r + k + 1) → ℂ),
      herm H w (∑ a, c a • v a) = ∑ a, star (c a) * herm H w (v a) := by
    intro c v w
    simp [herm, star_sum, star_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hisom : ∀ u v : U, Bf (f u) (f v) = Bf u v := by
    intro u v
    rw [hB, hB, hfsum, hfsum, husum, husum, hsum_l, hsum_l]
    apply Finset.sum_congr rfl; intro a _
    rw [hsum_r, hsum_r]
    congr 1
    apply Finset.sum_congr rfl; intro b _
    rw [hg]
  obtain ⟨g, hgB, hgf⟩ := _root_.witt_extension_theorem ℂ (Fin (2 * r + k + 1) → ℂ) Bf hsym hnd U f hinj hisom
  refine ⟨LinearMap.toMatrix' (g : (Fin (2 * r + k + 1) → ℂ) →ₗ[ℂ] (Fin (2 * r + k + 1) → ℂ)), ?_, fun i => ?_⟩
  · show _ * H * _ = H
    apply FLW.unitary_of_herm
    intro u v
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    have := hgB v u
    rw [hB, hB] at this
    exact this
  · rw [LinearMap.toMatrix'_mulVec]
    have := hgf (bU i)
    rw [hbU, hf] at this
    exact this
end PI.UnitaryGroupMassFormula.DLm.Lifts
