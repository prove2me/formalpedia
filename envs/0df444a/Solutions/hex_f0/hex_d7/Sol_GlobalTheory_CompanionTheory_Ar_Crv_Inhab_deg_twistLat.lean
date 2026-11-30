-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.Inhab.deg_twistLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:53:55.106812+00:00
-- url     : https://prove2.me/submissions/3f4ceec5-afd3-4c06-87bf-814906175238

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_isLatOf_latOf
import Theorems.hex_6d.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_deg_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped WithZero
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K)
open GlobalTheory.CompanionTheory.Ar.Crv.Inhab
variable (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module (RatFunc k) V]
  [FiniteDimensional (RatFunc k) V]
open Classical
namespace GlobalTheory.CompanionTheory.Ar.Crv.Inhab
theorem _root_.solution : deg (projLine k) (twistLat k V) = Module.finrank (RatFunc k) V := by
  rw [deg_eq (projLine k) (L := twistLat k V) (twistBasis k V) (fun i => isLatOf_latOf _ i _),
    finsum_eq_single _ (show (projLine k).I from none)]
  · simp only [twistBasis, Module.Basis.det_unitsSMul_self]
    simp [projLine, lineV, lineW, RatFunc.inftyValuation.X]
  · rintro (_ | q) hq
    · exact absurd rfl hq
    · simp [twistBasis, Module.Basis.det_self]
end GlobalTheory.CompanionTheory.Ar.Crv.Inhab
