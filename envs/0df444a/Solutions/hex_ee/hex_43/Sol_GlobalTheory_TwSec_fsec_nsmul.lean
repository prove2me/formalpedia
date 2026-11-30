-- Prove2me | solution 1 for GlobalTheory.TwSec.fsec_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:32:25.235957+00:00
-- url     : https://prove2.me/submissions/cd859fc5-665a-41de-bce8-fb73271f3543

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_43.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLift
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistModuleFreeAndGeneratorSummand
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_00.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGenerated

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.TwSec
namespace GlobalTheory.TwSec
theorem _root_.solution {q : ℕ} (i : ℤ) {U : Scheme.{0}} (c : ℕ) (f : Prim q Γ(U, ⊤) →₀ ULift.{1} (ZMod q)) :
    fsec q i (c • f) = c • fsec q i f := by
  show ofRings.sec (twF q i) U (Submodule.Quotient.mk _) = _
  rw [Submodule.Quotient.mk_smul]
  exact map_nsmul _ _ _
end GlobalTheory.TwSec
