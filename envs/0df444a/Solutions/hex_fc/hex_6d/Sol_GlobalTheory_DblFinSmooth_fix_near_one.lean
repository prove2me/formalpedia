-- Prove2me | solution 1 for GlobalTheory.DblFinSmooth.fix_near_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T14:18:52.65494+00:00
-- url     : https://prove2.me/submissions/41f59dcc-9814-419d-98ba-987eeb51224d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_64.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizableApproximation
import Definitions.hex_a7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingMeasure
import Theorems.hex_57.hex_84.Thm_GlobalTheory_DblFinSmooth_fst_eq_one_of_mem_UAt
import Theorems.hex_82.hex_94.Thm_GlobalTheory_DblFinSmooth_fix_schA_of_weil
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblFinSmooth
open ComplexConjugate
namespace GlobalTheory.DblFinSmooth
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (n d : ℕ) (Xs : Spc F E n) (W : Spc F E d) (M : Model σ Xs W) (χX χW : Chr F E) (om : Rep σ Xs W) (r s' r₁ s₁ : ℕ),
    IsPair B M χX χW om r s' r₁ s₁ →
    ∀ W₂ : Spc F E (d + d), W₂.J = dblGram finSumFinEquiv W.J → W₂.L = sumLat finSumFinEquiv W.L W.L →
    (∀ w, W₂.θ w = blkMat finSumFinEquiv (W.θ w) (-W.θ w)) →
    ∀ co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F Xs.J) (incM F W₂.J)) (Fin n × Fin (d + d)),
      (∀ x : Matrix (Fin n) (Fin (d + d)) E, ∃ y z : Fin n × Fin (d + d) → F,
        co.e (incM F x) = (fun i => algebraMap F (AF F) (y i), fun i => algebraMap F (AF F) (z i))) →
      (∀ u, (∀ i, u i ∈ diagSub (AE F E) finSumFinEquiv) → (co.e u).1 = 0) →
      (∀ u, (∀ i, u i ∈ antiSub (AE F E) finSumFinEquiv) → (co.e u).2 = 0) →
    ∀ om₂ : Rep σ Xs W₂, IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F Xs.J) (incM F W₂.J) co χX 1 om₂ →
    ∀ Ψ ∈ schA F (Fin n × Fin (d + d)), ∃ N ∈ 𝓝 (1 : UA σ W₂.J), ∀ u ∈ N, u ∈ UAt σ W₂ (sndA F) → om₂ (1, u) Ψ = Ψ := by
  intro F E _ _ _ _ _ σ B n d Xs W M χX χW om r s' r₁ s₁ hP W₂ _ _ _ co _ _ _ om₂ hweil Ψ hΨ
  let M₂ : Model σ Xs W₂ := ⟨co, fun _ _ => 0, 0, ∅⟩
  obtain ⟨U, hUo, hU⟩ := fix_schA_of_weil (M := M₂) (χW := 1) (om := om₂) hP.base hweil Ψ hΨ
  exact ⟨U, hUo.mem_nhds U.one_mem, fun u hu hfin => hU u hu (fst_eq_one_of_mem_UAt W₂ u hfin)⟩
end GlobalTheory.DblFinSmooth
