-- Prove2me | solution 1 for LateralTheory.E.LocFormPf.S_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:56:34.914593+00:00
-- url     : https://prove2.me/submissions/de1d3880-7da3-4700-a742-c0a1c0cc94cd

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf
import Theorems.hex_7a.hex_3b.Thm_LateralTheory_E_LocFormPf_sec_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf
namespace LateralTheory.E.LocFormPf
theorem _root_.solution (q : ℕ) (i : ℤ) (V : Scheme.{0}) (a : ULift.{1} (ZMod q)) (f : Prim q Γ(V, ⊤) →₀ ULift.{1} (ZMod q)) :
    S q i V (a • f) = a • S q i V f :=
  sec_smul q i V a (Submodule.Quotient.mk f)
end LateralTheory.E.LocFormPf
