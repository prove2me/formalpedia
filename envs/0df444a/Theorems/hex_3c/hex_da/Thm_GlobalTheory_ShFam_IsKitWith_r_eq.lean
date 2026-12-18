-- Prove2me | Theorems.hex_3c.hex_da.Thm_GlobalTheory_ShFam_IsKitWith_r_eq
-- name    : GlobalTheory.ShFam.IsKitWith.r_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:53:32.617063+00:00
-- url     : https://prove2.me/theorems/3cda2c28-8716-520c-b539-ea3fdfbe0d58
-- title:
--   Is Kit With: r eq
-- statement:
--   The Is Kit With construction uses the r eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsKitWithKitWith.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsKitWithKitWith.lean#L75-L76

import Mathlib
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LargeFor
import Definitions.hex_81.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PadTrueNormDetConst
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotIsBettiZero
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_3c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsKitWithKitWith
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_5f.hex_4a.Thm_GlobalTheory_HodgeDomain_BdData_r_eq
import Theorems.hex_f1.hex_c1.Thm_GlobalTheory_ShFam_IsBdOf_r_eq
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.LocM GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam
variable {D : D7}
variable {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} (F : StFam S κ) (s : FinalTheorems S κ) (L : CmList A) (jC : JC D)
open GlobalTheory.ShFam.IsKitWith
variable {F s L jC} {k : KitT s L jC} {d : s.Comp → D.what₂.Tau → ℝ} {x : ToroidalCompactificationData s} {P : PolOf x k.Φ} {cts : Ats S κ}
  {hj : jC.Pinned} {hA : AdmEx S κ} (h : IsKitWith F s L jC k d x P cts hj hA)
include h
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain

theorem GlobalTheory.ShFam.IsKitWith.r_eq (c : s.Comp) {z} (hz : z ∈ DomI D.what₂.Tau j (N - j)) :
    (k.B c).r z = x.r κ.σ₀ (s.toCpt L c z) := by sorry
