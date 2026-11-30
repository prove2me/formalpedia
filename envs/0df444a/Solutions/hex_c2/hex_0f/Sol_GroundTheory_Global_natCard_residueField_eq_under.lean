-- Prove2me | solution 1 for GroundTheory.Global.natCard_residueField_eq_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T01:43:53.923645+00:00
-- url     : https://prove2.me/submissions/bfd2ad0e-310b-42da-a437-b57d7c8739da

import Mathlib
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_fa.hex_1f.Def_GroundTheory_LocalFields_Ramification
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Theorems.hex_b6.hex_b2.Thm_GroundTheory_Global_natCard_residueField_integer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel
  GroundTheory.LocalField
open scoped WithZero Pointwise
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
  [Algebra (v.adicCompletion K) (w.adicCompletion L)]
  [ContinuousSMul (v.adicCompletion K) (w.adicCompletion L)]
  [IsScalarTower K (v.adicCompletion K) (w.adicCompletion L)]
omit [NumberField L] [IsGalois K L] [Algebra (v.adicCompletion K) (w.adicCompletion L)]
  [ContinuousSMul (v.adicCompletion K) (w.adicCompletion L)]
  [IsScalarTower K (v.adicCompletion K) (w.adicCompletion L)]
include v
namespace GroundTheory.Global
theorem _root_.solution :
    Nat.card 𝓀[v.adicCompletion K] = Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K)) := by
  rw [natCard_residueField_integer v, ← Ideal.over_def w.asIdeal v.asIdeal]
end GroundTheory.Global
