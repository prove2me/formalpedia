-- Prove2me | Theorems.hex_3a.hex_fb.Thm_Formalism_FourierDecayAlt_P_PBK_GermD_propG
-- name    : Formalism.FourierDecayAlt.P.PBK.GermD.propG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:39:42.489159+00:00
-- url     : https://prove2.me/theorems/3afbdf8d-09a8-54af-9a49-72f142acad2e
-- title:
--   Germ D: prop G
-- statement:
--   The Germ D construction uses the prop G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TendstoRatioPow.lean#L123-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TendstoRatioPow.lean#L123-L211

import Definitions.hex_55.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLpBzOfSup
import Definitions.hex_bf.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntegralInnerGermMoving
import Definitions.hex_ea.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoRatioPow
import Theorems.hex_ec.hex_8f.Thm_Formalism_FourierDecayAlt_P_PBK_GermBlockL2_propG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBK
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type} {s : ℕ} {β ε : ℂ} {Y : Finset ι} {ut : ι → ℂ → ℂ → H} {bt : ι → ℂ → H} {SS : ℝ}

theorem Formalism.FourierDecayAlt.P.PBK.GermD.propG (hG : GermD s β ε Y ut bt SS) :
    (∀ h ∈ Y, MemLp (bz s (bt h)) 2 volume ∧ ∫ z, ‖bz s (bt h) z‖ ^ 2 ≤ SS) ∧
    (∀ Xs : Finset ℂ, (∀ x ∈ Xs, x ≠ 0) →
      KB.BlockPSD (Y ×ˢ Xs) (Y ×ˢ Xs) (gramL volume (Uc s ut) (Uc s ut)) (gramL volume (Uc s ut) (Ac s β ε bt))
        (gramL volume (Ac s β ε bt) (Ac s β ε bt))) ∧
    (∃ B' : ℝ, ∀ h ∈ Y, ∀ x : ℂ, x ≠ 0 → ‖gramL volume (Ac s β ε bt) (Ac s β ε bt) (h, x) (h, x)‖ ≤ B') ∧
    ∀ h ∈ Y, ∀ h' ∈ Y, ∀ σ : ℂ,
      Tendsto (fun x => gramL volume (Ac s β ε bt) (Ac s β ε bt) (h, x) (h', x + σ)) (cocompact ℂ)
        (𝓝 (Nhat s β bt σ h h')) ∧
      Tendsto (fun x => gramL volume (Uc s ut) (Ac s β ε bt) (h, x) (h', x + σ)) (cocompact ℂ)
        (𝓝 (Nhat s β bt σ h h')) ∧
      Tendsto (fun x => conj (gramL volume (Uc s ut) (Ac s β ε bt) (h', x + σ) (h, x))) (cocompact ℂ)
        (𝓝 (Nhat s β bt σ h h')) := by sorry
