-- Prove2me | Theorems.hex_3d.hex_12.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_rec_8058e49c93af
-- name    : P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_rec_8058e49c93af
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:29:11.58343+00:00
-- url     : https://prove2.me/theorems/3d12c646-4b1c-416a-b113-0e6c1fd019d8
-- title:
--   P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At rec 8058e49c93af: P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At rec 8058e49c93af
-- statement:
--   The P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At rec 8058e49c93af construction uses the P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At rec 8058e49c93af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L104-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L104-L155

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IsMultiHomog_specFirst_e9679426b5b5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_rec_8058e49c93af (hV : ChowFormSectionVertical.Statement) (hA : MahlerSection.Statement)
    (hB : ChowFormBaseChange.Statement) (hAv : BaseChangeAvoid.Statement) (h : HermNorm n) {e δ : ℕ}
    {I : Ideal (MvPolynomial (Fin n) ℚ)} {f : MvPolynomial (Fin (e + 1) × Fin n) ℚ} {u : Fin n → 𝓞 ℚ}
    (hI : IsProjPrime I) (hf : IsChowForm I (e + 1) f) (hδ : IsMultiHomog δ f)
    (hu : linForm (fun j => (u j : ℚ)) ∉ I) :
    chowHtAt h (e + 1) δ f =
      chowHtAt h e δ (specFirst f fun j => (u j : ℚ)) +
        (vertTerm I (e + 1) u -
          cycleIntegral h (fundCycle (I.map (MvPolynomial.map (Rat.castHom ℂ)))) e
            (fsLog h fun j => Rat.castHom ℂ (u j))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowHeightRecQ».«chowHtAt_rec» := P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_rec_8058e49c93af
