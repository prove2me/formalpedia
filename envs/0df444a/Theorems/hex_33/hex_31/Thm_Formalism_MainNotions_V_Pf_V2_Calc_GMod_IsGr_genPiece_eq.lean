-- Prove2me | Theorems.hex_33.hex_31.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_IsGr_genPiece_eq
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.GMod.IsGr.genPiece_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:06:30.507378+00:00
-- url     : https://prove2.me/theorems/3331cc7b-0e4c-5397-bcff-b9d14e89ba2d
-- title:
--   Is Gr: gen Piece eq
-- statement:
--   The Is Gr construction uses the gen Piece eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L257-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L257-L292

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}

theorem Formalism.MainNotions.V.Pf.V2.Calc.GMod.IsGr.genPiece_eq {F : GMod B R k} (hF : F.IsGr 𝒜) (h𝒜 : ⨆ d, 𝒜 d = ⊤)
    {T : Finset F.M} {dg : F.M → Deg k} (hdg : ∀ x ∈ T, x ∈ F.gr (dg x))
    (hspan : Submodule.span R (T : Set F.M) = ⊤) (m : Deg k) :
    genPiece 𝒜 F T dg m = F.gr m := by sorry
