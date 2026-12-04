-- Prove2me | Theorems.hex_1d.hex_dc.Thm_GlobalTheory_VB_IsFrame_val_detUnit_pullback
-- name    : GlobalTheory.VB.IsFrame.val_detUnit_pullback
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:29:37.739479+00:00
-- url     : https://prove2.me/theorems/1ddc76b2-493b-5241-ad7a-24c6feb89b7c
-- title:
--   Is Frame: val det Unit pullback
-- statement:
--   The Is Frame construction uses the val det Unit pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToBidualNaturalityDualSheafTranspose.lean#L559-L569
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToBidualNaturalityDualSheafTranspose.lean#L559-L569

import Mathlib
import Definitions.hex_3c.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFrameOfForallExists
import Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
open GlobalTheory GlobalTheory.VB
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {ι : Type} [Fintype ι]
variable {r : ℕ}
open GlobalTheory.VB.IsFrame
variable [DecidableEq ι] {U' U'' : X.Opens} {e : ι → Γ(F, U)} {e' : ι → Γ(F, U')}
  {e'' : ι → Γ(F, U'')}

theorem GlobalTheory.VB.IsFrame.val_detUnit_pullback [F.IsQuasicoherent] (he : IsFrame e) (he' : IsFrame e') (f : Y ⟶ X)
    (h : V ≤ U) (h' : V ≤ U') {T : Y.Opens} (hT : T ≤ f ⁻¹ᵁ V) :
    (((he.pullback f).detUnit (he'.pullback f) (hT.trans (f.preimage_mono h))
      (hT.trans (f.preimage_mono h')) : Γ(Y, T)ˣ) : Γ(Y, T)) =
        (f.appLE V T hT).hom (he.detUnit he' h h' : Γ(X, V)) := by sorry
