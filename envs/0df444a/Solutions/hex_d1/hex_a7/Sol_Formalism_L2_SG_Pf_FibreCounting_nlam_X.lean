-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.nlam_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:25:44.336499+00:00
-- url     : https://prove2.me/submissions/bb04c6c2-98ee-4f9e-82e0-accb234b8d34

import Mathlib
import Definitions.hex_bc.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OrthXflagMaps
import Definitions.hex_bc.hex_dc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PerpIffOrth
import Theorems.hex_ba.hex_83.Thm_Formalism_L2_SG_Pf_nlam_mapsTo
import Theorems.hex_f7.hex_ca.Thm_Formalism_L2_SG_Pf_xflag_r


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T T' : D.host.E} {F : FlagG (VS D) D.R.rS T} (F0' : FlagG (VS D) D.R.rS T')
variable {F0'}
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution {Λ₀ : Submodule (𝓞 D.host.E) (VS D).V} {ν : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hν : ν ∈ NLam Λ₀ (lf D F0')) : ∀ y ∈ F0'.X, ν y ∈ F0'.X := by
  intro y hy
  have h := Formalism.L2.SG.Pf.nlam_mapsTo hν D.R.rS y (by rw [Formalism.L2.SG.Pf.xflag_r]; exact hy)
  rwa [Formalism.L2.SG.Pf.xflag_r] at h
end Formalism.L2.SG.Pf.FibreCounting
