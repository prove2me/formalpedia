-- Prove2me | Theorems.hex_04.hex_7a.Thm_P2M_Formalism_MainNotions_TestSideCounting_Re__le_scale_91310ed26362
-- name    : P2M_Formalism_MainNotions_TestSideCounting_Re__le_scale_91310ed26362
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:05:22.360621+00:00
-- url     : https://prove2.me/theorems/047a963c-57c8-54bf-a770-4a4ca604066c
-- title:
--   P2 M Formalism Main Notions Test Side Counting Re  le scale 91310ed26362: P2 M Formalism Main Notions Test Side Counting Re  le scale 91310ed26362
-- statement:
--   The P2 M Formalism Main Notions Test Side Counting Re  le scale 91310ed26362 construction uses the P2 M Formalism Main Notions Test Side Counting Re  le scale 91310ed26362 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DualWeylZeroConst.lean#L54-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DualWeylZeroConst.lean#L54-L71

import Definitions.hex_b3.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneMemH0WeightZero
import Definitions.hex_f9.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DualWeylZeroConst
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.MainNotions.G.LatticeSystems (lb_D lb_D_det)
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}

theorem P2M_Formalism_MainNotions_TestSideCounting_Re__le_scale_91310ed26362 (h : HidaSetting p n' W Qq O Kf ι σ j w) (m r : ℕ) (X : Fin n' → Fin (m + 1) → ℤ)
    (hd : IsDominant X) (e : Edge W Qq (m + 1)) (he : IsEdge p n' r e) (M : ℕ) (hM : ordMax r X ≤ M) :
    Re' p ι σ w r X e ≤ scale (algebraMap O Kf w ^ (-(M : ℤ))) (dualLat O Kf (HL (O := O) ι σ X e.tgt)) := by sorry

alias «Formalism».«MainNotions».«TestSideCounting».«Re'_le_scale» := P2M_Formalism_MainNotions_TestSideCounting_Re__le_scale_91310ed26362
