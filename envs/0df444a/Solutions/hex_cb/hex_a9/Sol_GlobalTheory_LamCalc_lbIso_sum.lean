-- Prove2me | solution 1 for GlobalTheory.LamCalc.lbIso_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:23:22.10106+00:00
-- url     : https://prove2.me/submissions/57f58b3c-5519-4acb-b84c-446b5236a5b7

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Theorems.hex_ab.hex_17.Thm_GlobalTheory_LamCalc_exists_gen_tensor
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.LamCalc
open GlobalTheory.PrimNorm
variable {X X' Y : Scheme.{0}}
namespace GlobalTheory.LamCalc
theorem _root_.solution {L : LB X} {M : LB X'} {K K' J J' : Type} [Fintype K] [Fintype K'] [Fintype J] [Fintype J']
    {φ : K → (Y ⟶ X)} {ε : K → ℤ} {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ}
    {ψ : J → (Y ⟶ X')} {δ : J → ℤ} {ψ' : J' → (Y ⟶ X')} {δ' : J' → ℤ}
    (h : LBIso (LB.LinComb L φ ε) (LB.LinComb M ψ δ)) (h' : LBIso (LB.LinComb L φ' ε') (LB.LinComb M ψ' δ')) :
    LBIso (LB.LinComb L (Sum.elim φ φ') (Sum.elim ε ε')) (LB.LinComb M (Sum.elim ψ ψ') (Sum.elim δ δ')) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  have l₁ : ∀ p : (J ⊕ J' → M.ι) × (K ⊕ K' → L.ι),
      LB.wchart M (Sum.elim ψ ψ') p.1 ⊓ LB.wchart L (Sum.elim φ φ') p.2 ≤
        LB.wchart M ψ (p.1 ∘ Sum.inl) ⊓ LB.wchart L φ (p.2 ∘ Sum.inl) := fun p y hy =>
    ⟨Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy.1 (.inl k), Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy.2 (.inl k)⟩
  have l₂ : ∀ p : (J ⊕ J' → M.ι) × (K ⊕ K' → L.ι),
      LB.wchart M (Sum.elim ψ ψ') p.1 ⊓ LB.wchart L (Sum.elim φ φ') p.2 ≤
        LB.wchart M ψ' (p.1 ∘ Sum.inr) ⊓ LB.wchart L φ' (p.2 ∘ Sum.inr) := fun p y hy =>
    ⟨Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy.1 (.inr k), Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy.2 (.inr k)⟩
  refine exists_gen_tensor (C := LB.div (LB.LinComb M (Sum.elim ψ ψ') (Sum.elim δ δ'))
    (LB.LinComb L (Sum.elim φ φ') (Sum.elim ε ε'))) (A := LB.div (LB.LinComb M ψ δ) (LB.LinComb L φ ε))
    (B := LB.div (LB.LinComb M ψ' δ') (LB.LinComb L φ' ε')) (fun p => (p.1 ∘ Sum.inl, p.2 ∘ Sum.inl))
    (fun p => (p.1 ∘ Sum.inr, p.2 ∘ Sum.inr)) l₁ l₂ (fun y p q hp hq => ?_) w hw w' hw'
  refine ((gm_div _ _ (𝟙 Y) y p q ⟨hp, hq⟩).trans (congrArg₂ (fun a b => a * b⁻¹)
    (gm_linComb M _ _ (𝟙 Y) y p.1 q.1 hp.1 hq.1) (gm_linComb L _ _ (𝟙 Y) y p.2 q.2 hp.2 hq.2))).trans (Eq.symm ?_)
  refine (congrArg₂ (· * ·)
    ((gm_div (LB.LinComb L φ ε) (LB.LinComb M ψ δ) (𝟙 Y) y (p.1 ∘ Sum.inl, p.2 ∘ Sum.inl) (q.1 ∘ Sum.inl, q.2 ∘ Sum.inl)
      ⟨l₁ p hp, l₁ q hq⟩).trans (congrArg₂ (fun a b => a * b⁻¹)
      (gm_linComb M ψ δ (𝟙 Y) y _ _ (l₁ p hp).1 (l₁ q hq).1) (gm_linComb L φ ε (𝟙 Y) y _ _ (l₁ p hp).2 (l₁ q hq).2)))
    ((gm_div (LB.LinComb L φ' ε') (LB.LinComb M ψ' δ') (𝟙 Y) y (p.1 ∘ Sum.inr, p.2 ∘ Sum.inr)
      (q.1 ∘ Sum.inr, q.2 ∘ Sum.inr) ⟨l₂ p hp, l₂ q hq⟩).trans (congrArg₂ (fun a b => a * b⁻¹)
      (gm_linComb M ψ' δ' (𝟙 Y) y _ _ (l₂ p hp).1 (l₂ q hq).1)
      (gm_linComb L φ' ε' (𝟙 Y) y _ _ (l₂ p hp).2 (l₂ q hq).2)))).trans ?_
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, mul_inv]
  exact mul_mul_mul_comm _ _ _ _
end GlobalTheory.LamCalc
