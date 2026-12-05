-- Prove2me | solution 1 for GlobalTheory.IntTerm.isFrame_recFrame
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:09:18.842571+00:00
-- url     : https://prove2.me/submissions/9a97ffc7-3ba2-4dee-ac32-ef3678160d6d

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_7a.hex_a1.Thm_GlobalTheory_IntTerm_isFrame_spFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
theorem solution (u : D.what₂.Word) :
    IsFrame (starRingEnd D.host.E) (D.sp.Y 0).gram (((D.mem u).A.T : ℕ) : D.host.E) (recFrame D u) := by
  have h := isFrame_spFrame D.sp (inv_ne_zero (D.cOf_ne u))
  have hc := D.cOf_ne u
  have hs : star (D.cOf u) ≠ 0 := star_ne_zero.2 hc
  have e : D.cOf u * star (D.cOf u) * ((D.mem u).A.T : D.host.E) = ((D.mem D.u₀).A.T : D.host.E) := by
    rw [bridge_star_holds D.R D.host]; exact D.cOf_eq u
  rwa [D.sp_T, ← e, star_inv₀, show (D.cOf u)⁻¹ * (star (D.cOf u))⁻¹ *
    (D.cOf u * star (D.cOf u) * ((D.mem u).A.T : D.host.E)) = ((D.mem u).A.T : D.host.E) by field_simp] at h
