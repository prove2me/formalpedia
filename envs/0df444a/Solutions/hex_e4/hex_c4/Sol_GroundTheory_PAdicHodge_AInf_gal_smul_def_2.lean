-- Prove2me | solution 2 for GroundTheory.PAdicHodge.AInf.gal_smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:52:49.073865+00:00
-- url     : https://prove2.me/submissions/3020c095-b5f1-4970-b334-96e13a86cc0d

import Mathlib
import Definitions.hex_7c.hex_cf.Def_GroundTheory_PAdicHodge_KerFontaineThetaCompFrobeniusEquivSymmPow
import Definitions.hex_0b.hex_79.Def_GroundTheory_PAdicHodge_AInfTopology
import Definitions.hex_90.hex_66.Def_GroundTheory_PAdicHodge_TiltMap
import Definitions.hex_40.hex_f7.Def_GroundTheory_PAdicHodge_TiltAlgebra
import Definitions.hex_e1.hex_ec.Def_GroundTheory_PAdicHodge_GaloisOnCp
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.AInf
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
theorem solution (σ : Gal(PadicAlgCl p/K)) (x : AInf ℂ_[p] p) : σ • x = galMap σ x := by 
  rfl
