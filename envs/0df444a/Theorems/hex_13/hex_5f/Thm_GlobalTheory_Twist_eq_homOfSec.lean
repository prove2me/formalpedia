-- Prove2me | Theorems.hex_13.hex_5f.Thm_GlobalTheory_Twist_eq_homOfSec
-- name    : GlobalTheory.Twist.eq_homOfSec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:42:14.462745+00:00
-- url     : https://prove2.me/theorems/135f9adf-7c23-42c5-b9ad-b7f56c710459
-- title:
--   Twist: eq hom Of Sec
-- statement:
--   The Twist construction uses the eq hom Of Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/PreservesFiniteColimitsTwistFunctor.lean#L711-L720
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/PreservesFiniteColimitsTwistFunctor.lean#L711-L720

import Mathlib
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res le_iSup_inf unitMod homOfLinear isoOfLinear toMod
  resG_g_self resG_cocycle)
open GlobalTheory
open GlobalTheory.Twist
variable {X Y : Scheme.{0}} {F G H : X.Modules} {L M N : LB X}

theorem GlobalTheory.Twist.eq_homOfSec (hL : L.IsLB) (hM : M.IsLB) (w : LB.Sec (LB.div M L))
    (φ : twist F L ⟶ twist F M)
    (h : ∀ (V : X.Opens) (s : Γ(twist F L, V)) (p : M.ι) (q : L.ι),
      resM F (inf_le_left : V ⊓ M.U p ⊓ L.U q ≤ V ⊓ M.U p) (coord (φ.app V s) p) =
        resG X (inf_le_inf_right _ inf_le_right : V ⊓ M.U p ⊓ L.U q ≤ M.U p ⊓ L.U q)
          (LB.homCoord w p q) • resM F (inf_le_inf_right _ inf_le_left) (coord s q)) :
    φ = homOfSec F hL hM w := by sorry
