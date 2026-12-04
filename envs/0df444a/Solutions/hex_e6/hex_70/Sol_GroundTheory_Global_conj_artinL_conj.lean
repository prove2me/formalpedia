-- Prove2me | solution 1 for GroundTheory.Global.conj_artinL_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:06:21.611168+00:00
-- url     : https://prove2.me/submissions/24b4961d-ca90-4570-9e37-61da89d51f47

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Theorems.hex_0d.hex_f5.Thm_GroundTheory_Global_conj_artinTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField Filter Topology ComplexConjugate
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
theorem solution (f : Gal(L/K) → ℂ) (s : ℂ) :
    conj (artinL K L f (conj s)) = artinL K L (fun g => conj (f g)) s := by
  rw [artinL, artinL, ← Complex.exp_conj, artinLogL, artinLogL, Complex.conj_tsum]
  simp only [artinLocalLog, Complex.conj_tsum, conj_artinTerm]
