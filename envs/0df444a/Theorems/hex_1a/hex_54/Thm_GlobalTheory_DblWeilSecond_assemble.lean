-- Prove2me | Theorems.hex_1a.hex_54.Thm_GlobalTheory_DblWeilSecond_assemble
-- name    : GlobalTheory.DblWeilSecond.assemble
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:55:33.312189+00:00
-- url     : https://prove2.me/theorems/1a5406f3-cd35-59db-bd44-4c170b47f6da
-- title:
--   Dbl Weil Second: assemble
-- statement:
--   The Dbl Weil Second construction uses the assemble property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairLocalIntegral.lean#L19-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairLocalIntegral.lean#L19-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_5e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopCMulBlk
import Definitions.hex_f6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairLatticeMeasure
import Definitions.hex_d5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairLocalIntegral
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblWeilSecond

theorem GlobalTheory.DblWeilSecond.assemble {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n d : ℕ} {Xs : Spc F E n} {W : Spc F E d} {W₂ : Spc F E (d + d)} {χX : Chr F E}
    (om : Rep σ Xs W) (om₂ : Rep σ Xs W₂) (i : UA σ W.J × UA σ W.J →* UA σ W₂.J)
    (e : (((Fin n × Fin d ⊕ Fin n × Fin d) → AF F) → ℂ) →ₗ[ℂ] ((Fin n × Fin (d + d) → AF F) → ℂ))
    (hpres : ∀ h, ∀ Φ ∈ schA F (Fin n × Fin d), om (1, h) Φ ∈ schA F (Fin n × Fin d))
    (hdiag : ∀ h : UA σ W.J, ∀ Φ₁ ∈ schA F (Fin n × Fin d), ∀ Φ₂ ∈ schA F (Fin n × Fin d),
      om₂ (1, i (h, h)) (e (boxC Φ₁ Φ₂)) =
        ((χX (Matrix.GeneralLinearGroup.det h.1) : Circle) : ℂ) • e (boxC (om (1, h) Φ₁) (om (1, h) Φ₂)))
    (hfirst : ∀ h : UA σ W.J, ∀ Φ₁ ∈ schA F (Fin n × Fin d), ∀ Φ₂ ∈ schA F (Fin n × Fin d),
      om₂ (1, i (h, 1)) (e (boxC Φ₁ Φ₂)) = e (boxC (om (1, h) Φ₁) Φ₂))
    (h' : UA σ W.J) (Φ₁ : _) (hΦ₁ : Φ₁ ∈ schA F (Fin n × Fin d)) (Φ₂ : _) (hΦ₂ : Φ₂ ∈ schA F (Fin n × Fin d)) :
    om₂ (1, i (1, h')) (e (boxC Φ₁ Φ₂)) =
      ((χX (Matrix.GeneralLinearGroup.det h'.1) : Circle) : ℂ) • e (boxC Φ₁ (om (1, h') Φ₂)) := by sorry
