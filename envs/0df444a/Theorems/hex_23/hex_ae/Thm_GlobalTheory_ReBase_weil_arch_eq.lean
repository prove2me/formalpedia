-- Prove2me | Theorems.hex_23.hex_ae.Thm_GlobalTheory_ReBase_weil_arch_eq
-- name    : GlobalTheory.ReBase.weil_arch_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:41:58.460357+00:00
-- url     : https://prove2.me/theorems/23ae147f-df55-51ae-b134-3d8963c40731
-- title:
--   Re Base: weil arch eq
-- statement:
--   The Re Base construction uses the weil arch eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ReBaseArch.lean#L210-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ReBaseArch.lean#L210-L234

import Mathlib
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_89.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProductMap
import Definitions.hex_2a.hex_e5.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseArch
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ReBase
open GlobalTheory.WeilSchUnique
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ReBase.weil_arch_eq {σ : E →ₐ[F] E} (hσ : IsCMExt F E σ) {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W}
    {ψ : AddChar (AF F) ℂ} {χX χW χX₁ χW₁ : Chr F E} (hψ : IsStd ψ) (hX : ∀ i j, σ (X.J j i) = X.J i j) (hXd : X.J.det ≠ 0)
    (hW : ∀ i j, σ (W.J j i) = -W.J i j) (hWd : W.J.det ≠ 0)
    (hχX : ∀ z : (AE F E)ˣ, At (evI F) ((z : AE F E) - 1) → χX z = χX₁ z)
    (hχW : ∀ z : (AE F E)ˣ, At (evI F) ((z : AE F E) - 1) → χW z = χW₁ z)
    {om om₁ : Rep σ X W} (h : M.IsWeil ψ χX χW om) (h₁ : M.IsWeil ψ χX₁ χW₁ om₁)
    {g : UA σ X.J} (hg : g ∈ UAt σ X (evI F)) {k : UA σ W.J} (hk : k ∈ UAt σ W (evI F)) :
    ∀ Φ ∈ schA F (Fin n × Fin d), om (g, k) Φ = om₁ (g, k) Φ := by sorry
