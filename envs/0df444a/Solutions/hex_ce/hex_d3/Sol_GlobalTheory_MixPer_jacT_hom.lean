-- Prove2me | solution 1 for GlobalTheory.MixPer.jacT_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T03:59:20.063845+00:00
-- url     : https://prove2.me/submissions/be5f0c27-07d7-4066-899c-f3382af1ed93

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_a8.hex_7c.Thm_GlobalTheory_MixPer_JacHom_ptT_mul
import Theorems.hex_b9.hex_63.Thm_GlobalTheory_MixPer_JacHom_cenT_mul
import Theorems.hex_b9.hex_d6.Thm_GlobalTheory_MixPer_JacHom_jacT_mul
import Theorems.hex_9d.hex_2d.Thm_GlobalTheory_MixPer_JacHom_cenT_nB_mul_nC
import Theorems.hex_91.hex_28.Thm_GlobalTheory_MixPer_JacHom_jacT_mul_levi
import Theorems.hex_1b.hex_ac.Thm_GlobalTheory_MixPer_JacHom_heisenberg_target_point_central_conj_embedded_anisotropic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory.MixPer.JacHom
namespace GlobalTheory.MixPer
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (T T₀ S : HSp D) (ρ : ℕ) (d : HypDec T T₀ ρ)
    (y : Mx D S.rank ρ), (∀ u ∈ UX D ρ, y ⬝ u.1 = y) → (∀ b c, cenT d S y (d.nB b * d.nC c) = d.qT S c y) ∧
    (∀ n ∈ flagN d, ∀ n' ∈ flagN d, ptT d S y (n * n') = ptT d S y n + ptT d S y n' ∧
      cenT d S y (n * n') = cenT d S y n + cenT d S y n' + symplOH S T₀ (ptT d S y n) (ptT d S y n') ∧
      ∀ f, jacT ψ d S y (n * n') f = jacT ψ d S y n (jacT ψ d S y n' f)) ∧
    (∀ n ∈ flagN d, ∀ u ∈ UX D ρ, jacT ψ d S y (n * d.levi u) = jacT ψ d S y n) ∧
    ∀ n g, ptT d S y (d.emb0 g * n * (d.emb0 g)⁻¹) = actO S T₀ 1 g (ptT d S y n) ∧
      cenT d S y (d.emb0 g * n * (d.emb0 g)⁻¹) = cenT d S y n := by
  intro D ψ T T₀ S ρ d y hy
  exact ⟨fun b c => cenT_nB_mul_nC d S y hy b c,
    fun n hn n' hn' => ⟨ptT_mul d S y hy hn hn', cenT_mul d S y hy hn hn', jacT_mul ψ d S y hy hn hn'⟩,
    fun n _ u hu => jacT_mul_levi ψ d S y hy n hu, fun n g => heisenberg_target_point_central_conj_embedded_anisotropic d S y n g⟩
end GlobalTheory.MixPer
