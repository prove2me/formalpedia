-- Prove2me | solution 1 for GlobalTheory.ModelChar.finEv_local_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:02:04.775093+00:00
-- url     : https://prove2.me/submissions/e58897dd-c665-4eb9-838c-5a9b626ab352

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_1f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousInfIdele
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfTameLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.ModelChar
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.ModelChar
theorem _root_.solution (v : HeightOneSpectrum (𝓞 L)) (x : (v.adicCompletion L)ˣ) :
    Units.map (finEv v) (localIdele L v x) = x := by
  classical
  apply Units.ext
  exact Function.update_self v (x : v.adicCompletion L) (fun w : HeightOneSpectrum (𝓞 L) => (1 : w.adicCompletion L))
end GlobalTheory.ModelChar
