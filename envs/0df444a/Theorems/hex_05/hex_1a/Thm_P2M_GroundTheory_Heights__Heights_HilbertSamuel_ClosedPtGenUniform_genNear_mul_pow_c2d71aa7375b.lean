-- Prove2me | Theorems.hex_05.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtGenUniform_genNear_mul_pow_c2d71aa7375b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtGenUniform_genNear_mul_pow_c2d71aa7375b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:03:57.574757+00:00
-- url     : https://prove2.me/theorems/051ab48c-91ac-53d6-9ac9-4a850874399b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Gen Uniform gen Near mul pow c2d71aa7375b: P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Gen Uniform gen Near mul pow c2d71a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Gen Uniform gen Near mul pow c2d71aa7375b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Closed Pt Gen Uniform gen Near mul pow c2d71aa7375b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PClosedPtGenUniform.lean#L41-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PClosedPtGenUniform.lean#L41-L53

import Mathlib
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_eb.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClosedPtGenUniform
import Definitions.hex_6a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGradedSubmodules
import Definitions.hex_43.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClosedPtFibreLift
import Definitions.hex_32.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartNakayamaGen
import Definitions.hex_67.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearMul
import Definitions.hex_b2.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PClosedPtGenUniform
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_a8.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_pow_d8f8cabc5022

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.Inter.AvoidRing (isMultiHomog_mul isMultiHomog_pow)
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ClosedPtGenUniform
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {𝓜 : (K → ℤ) → Submodule S M}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtGenUniform_genNear_mul_pow_c2d71aa7375b (hM : GenNearMul.Statement) (hgr : KH.IsMGraded S ι 𝓜) {W : Ideal (MRingOver S ι)}
    (hW : W ≤ Module.annihilator (MRingOver S ι) M) {d n : K → ℤ} {f g : MRingOver S ι} {δ γ : K → ℕ}
    (hf : IsMultiHomog f δ) (hg : IsMultiHomog g γ) (hfd : GenNear S ι 𝓜 d f δ)
    (hgn : GenNear S ι (KH.quotPart S W) n g γ) :
    ∀ a : ℕ, GenNear S ι 𝓜 (d + a • n) (f * g ^ a) (δ + a • γ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ClosedPtGenUniform».«genNear_mul_pow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClosedPtGenUniform_genNear_mul_pow_c2d71aa7375b
