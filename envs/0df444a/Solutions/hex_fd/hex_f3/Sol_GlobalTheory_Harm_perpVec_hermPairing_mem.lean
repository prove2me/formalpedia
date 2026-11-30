-- Prove2me | solution 1 for GlobalTheory.Harm.perpVec_hermPairing_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:37:39.164766+00:00
-- url     : https://prove2.me/submissions/fb0c0b54-da6f-4861-b7b9-0554d80eb2c6

import Mathlib
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TraceHermNondegenerate
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SpanGridPerpVecEqOrbitSpanOfLe
import Definitions.hex_20.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L1NormRowBlockLeadingMinorProductLe
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.pairingMatrix_apply



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.TB (perpVec)
open GlobalTheory GlobalTheory.Harm
open GlobalTheory.MvPoly GlobalTheory.GridSize
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {Λ : Submodule (𝓞 E) (Fin n → E)}
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {Λ : Submodule (𝓞 E) (Fin n → E)}
namespace GlobalTheory.Harm
namespace _root_.GlobalTheory.Harm
theorem _root_.solution
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, IsIntegral ℤ (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm 1 x y)) {p : ℕ}
    {e e' : Fin p → Fin n → E} {g : Fin n → E} (he : ∀ a, e a ∈ Λ) (he' : ∀ a, e' a ∈ Λ)
    (hg : g ∈ Λ) : _root_.ReciprocityTheory.ChartRestriction.G.TB.perpVec (_root_.GlobalTheory.Harm.hermPairing E n) e e' g ∈ Λ := by
  classical
  unfold _root_.ReciprocityTheory.ChartRestriction.G.TB.perpVec
  set M := _root_.ReciprocityTheory.ChartRestriction.G.TB.hMat (_root_.GlobalTheory.Harm.hermPairing E n) e e' with hM
  have hMint : ∀ i j, IsIntegral ℤ (M i j) := fun i j => hint _ (he' i) _ (he j)
  let Mo : Matrix (Fin p) (Fin p) (𝓞 E) := fun i j => ⟨M i j, hMint i j⟩
  have hMo : M = (algebraMap (𝓞 E) E).mapMatrix Mo := by ext i j; rfl
  have key : ∀ (c : 𝓞 E) (x : Fin n → E), x ∈ Λ → ((c : E) • x) ∈ Λ :=
    fun c x hx => Λ.smul_mem c hx
  apply Λ.sub_mem
  · rw [hMo, ← RingHom.map_det]
    exact key _ _ hg
  · refine Λ.sum_mem fun a _ => Λ.sum_mem fun a' _ => ?_
    have hga : IsIntegral ℤ (_root_.GlobalTheory.Harm.hermPairing E n g (e a)) := hint _ hg _ (he a)
    rw [hMo, ← RingHom.map_adjugate]
    have hc : (algebraMap (𝓞 E) E).mapMatrix Mo.adjugate a a'
        * _root_.GlobalTheory.Harm.hermPairing E n g (e a)
        = ((Mo.adjugate a a' * ⟨_, hga⟩ : 𝓞 E) : E) := by
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
      rfl
    rw [hc]
    exact key _ _ (he' a')
end _root_.GlobalTheory.Harm
end GlobalTheory.Harm
