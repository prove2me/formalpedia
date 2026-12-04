-- Prove2me | Theorems.hex_31.hex_7a.Thm_P2M_GlobalTheory_VB_germ_cokernel___eq_zero_iff_5fe33d31694a
-- name    : P2M_GlobalTheory_VB_germ_cokernel___eq_zero_iff_5fe33d31694a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:06:39.866575+00:00
-- url     : https://prove2.me/theorems/317af2dc-92b8-53cf-849d-ea86c2d4cd59
-- title:
--   P2 M Global Theory VB germ cokernel   eq zero iff 5fe33d31694a: P2 M Global Theory VB germ cokernel   eq zero iff 5fe33d31694a
-- statement:
--   The P2 M Global Theory VB germ cokernel   eq zero iff 5fe33d31694a construction uses the P2 M Global Theory VB germ cokernel   eq zero iff 5fe33d31694a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsTorsionFreeOfForallExists.lean#L252-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsTorsionFreeOfForallExists.lean#L252-L256

import Mathlib
import Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover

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
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {r s : ℕ}
variable [IsIntegral X]

theorem P2M_GlobalTheory_VB_germ_cokernel___eq_zero_iff_5fe33d31694a (i : G ⟶ F) (h : genericPoint X ∈ V) (s : Γ(F, V)) :
    (cokernel i).presheaf.germ V _ h ((cokernel.π i).app V s) = 0 ↔ s ∈ (satSub i).sec V := by sorry

alias «GlobalTheory».«VB».«germ_cokernel_π_eq_zero_iff» := P2M_GlobalTheory_VB_germ_cokernel___eq_zero_iff_5fe33d31694a
