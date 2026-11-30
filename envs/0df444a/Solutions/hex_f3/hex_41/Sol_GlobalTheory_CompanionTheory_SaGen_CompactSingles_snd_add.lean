-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.CompactSingles.snd_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:16:52.45043+00:00
-- url     : https://prove2.me/submissions/c3951056-7f6b-434d-9713-d27b19826e4d

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Definitions.hex_47.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSpecialUnitarySupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.CompactSingles
open GlobalTheory.CompanionTheory.StrongApproxSub GlobalTheory.CompanionTheory.Sa2Prod
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SaGen.CompactSingles
theorem _root_.solution (a b : AF F) (v : HeightOneSpectrum (𝓞 F)) :
    evalV F v (sndA F (a + b)) = evalV F v (sndA F a) + evalV F v (sndA F b) := by
  rw [map_add, map_add]
end GlobalTheory.CompanionTheory.SaGen.CompactSingles
