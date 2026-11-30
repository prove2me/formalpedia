-- Prove2me | solution 1 for GlobalTheory.KS.AdjDlog.exists_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:52.581035+00:00
-- url     : https://prove2.me/submissions/f9b6bc21-3b2d-41dd-8bfd-4896b901ceac

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsAlongGroupHom
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms
import Theorems.hex_3e.hex_9d.Thm_GlobalTheory_KS_AdjDlog_val_res
import Theorems.hex_e4.hex_1e.Thm_GlobalTheory_KS_AdjDlog_pbT_g_self
import Theorems.hex_fd.hex_08.Thm_GlobalTheory_KS_AdjDlog_iso_rel
import Theorems.hex_33.hex_07.Thm_GlobalTheory_KS_AdjDlog_sq_g
import Theorems.hex_e0.hex_40.Thm_GlobalTheory_KS_AdjDlog_le_wchart
import Theorems.hex_e9.hex_04.Thm_GlobalTheory_KS_rsT_rsT
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.AdjDlog
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.KS.AdjDlog
theorem _root_.solution {L : LB X} (hL : L.IsLB) (ψ ψ' : Sq → (Z ⟶ X)) (i₀ : L.ι)
    (H : LBIso (LB.LinComb L ψ sqε) (LB.LinComb L ψ' sqε))
    (h₀ : ⊤ ≤ ψ ⟨∅⟩ ⁻¹ᵁ L.U i₀) (h₁ : ⊤ ≤ ψ ⟨{1}⟩ ⁻¹ᵁ L.U i₀)
    (h₀' : ⊤ ≤ ψ' ⟨∅⟩ ⁻¹ᵁ L.U i₀) (h₁' : ⊤ ≤ ψ' ⟨{1}⟩ ⁻¹ᵁ L.U i₀)
    (V V' : L.ι → Z.Opens) (h₂ : ∀ i, V i ≤ ψ ⟨{0}⟩ ⁻¹ᵁ L.U i) (h₃ : ∀ i, V i ≤ ψ ⟨{0, 1}⟩ ⁻¹ᵁ L.U i)
    (h₂' : ∀ i, V' i ≤ ψ' ⟨{0}⟩ ⁻¹ᵁ L.U i) (h₃' : ∀ i, V' i ≤ ψ' ⟨{0, 1}⟩ ⁻¹ᵁ L.U i) :
    ∃ W : ∀ i k, Γ(Z, V' i ⊓ V k)ˣ, ∀ i k i' k' (O : Z.Opens), O ≤ V' i ⊓ V k → O ≤ V' i' ⊓ V k' →
      rsT (W i k).val O * pbT (ψ' ⟨{0}⟩) (L.g i i').val O * pbT (ψ ⟨{0, 1}⟩) (L.g k k').val O =
        pbT (ψ' ⟨{0, 1}⟩) (L.g i i').val O * pbT (ψ ⟨{0}⟩) (L.g k k').val O * rsT (W i' k').val O := by
  obtain ⟨w, hw⟩ := H
  have a := fun i => le_wchart L ψ i₀ i h₀ h₁ (h₂ i) (h₃ i)
  have a' := fun i => le_wchart L ψ' i₀ i h₀' h₁' (h₂' i) (h₃' i)
  have b : ∀ i k, V' i ⊓ V k ≤ LB.wchart L ψ' (idx i₀ i) ⊓ LB.wchart L ψ (idx i₀ k) := fun i k =>
    inf_le_inf (a' i) (a k)
  refine ⟨fun i k => res (b i k) (w.s (idx i₀ i, idx i₀ k)), fun i k i' k' O hO hO' => ?_⟩
  have c : O ≤ (LB.wchart L ψ' (idx i₀ i) ⊓ LB.wchart L ψ (idx i₀ k)) ⊓
      (LB.wchart L ψ' (idx i₀ i') ⊓ LB.wchart L ψ (idx i₀ k')) := le_inf (hO.trans (b i k)) (hO'.trans (b i' k'))
  have c₁ : O ≤ LB.wchart L ψ (idx i₀ k) ⊓ LB.wchart L ψ (idx i₀ k') :=
    c.trans (inf_le_inf inf_le_right inf_le_right)
  have c₂ : O ≤ LB.wchart L ψ' (idx i₀ i) ⊓ LB.wchart L ψ' (idx i₀ i') :=
    c.trans (inf_le_inf inf_le_left inf_le_left)
  have e₂ := iso_rel w hw (idx i₀ i) (idx i₀ i') (idx i₀ k) (idx i₀ k') c₂ c₁
  have r₁ : rsT (res (b i k) (w.s (idx i₀ i, idx i₀ k))).val O = rsT (w.s (idx i₀ i, idx i₀ k)).val O :=
    (congrArg (rsT · O) (val_res (b i k) _)).trans (rsT_rsT (b i k) hO _)
  have r₂ : rsT (res (b i' k') (w.s (idx i₀ i', idx i₀ k'))).val O = rsT (w.s (idx i₀ i', idx i₀ k')).val O :=
    (congrArg (rsT · O) (val_res (b i' k') _)).trans (rsT_rsT (b i' k') hO' _)
  have g₁ := sq_g L ψ _ _ c₁
  have g₂ := sq_g L ψ' _ _ c₂
  change _ * pbT _ (L.g k k').val O * pbT _ (L.g i₀ i₀).val O = pbT _ (L.g i₀ i₀).val O * pbT _ (L.g k k').val O at g₁
  change _ * pbT _ (L.g i i').val O * pbT _ (L.g i₀ i₀).val O = pbT _ (L.g i₀ i₀).val O * pbT _ (L.g i i').val O at g₂
  rw [pbT_g_self hL _ _ (le_top.trans h₀), pbT_g_self hL _ _ (le_top.trans h₁), _root_.mul_one, _root_.one_mul] at g₁
  rw [pbT_g_self hL _ _ (le_top.trans h₀'), pbT_g_self hL _ _ (le_top.trans h₁'), _root_.mul_one, _root_.one_mul] at g₂
  have alg : ∀ y y' x x' a a' b b' d d' : Γ(Z, O), y = x → y' = x' → x * a = a' * x' → a * b = d → a' * b' = d' →
      y * b' * d = d' * b * y' := by
    rintro y y' _ _ a a' b b' _ _ rfl rfl h rfl rfl
    linear_combination (b * b') * h
  exact alg _ _ _ _ _ _ _ _ _ _ r₁ r₂ e₂ g₁ g₂
end GlobalTheory.KS.AdjDlog
