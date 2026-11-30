-- Prove2me | solution 1 for GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:39:33.795136+00:00
-- url     : https://prove2.me/submissions/b3868337-58d4-4cde-b465-f4e907592201

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_79.hex_36.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjInvariantCharacterMem
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Theorems.hex_44.hex_78.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_restrictedProduct
import Theorems.hex_96.hex_09.Thm_GlobalTheory_AdelicUnitaryTop_properSpace_adicCompletion
import Theorems.hex_97.hex_0d.Thm_GlobalTheory_AdelicUnitaryTop_countable_heightOneSpectrum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Topology Filter
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.AdelicUnitaryTop
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.AdelicUnitaryTop
theorem _root_.solution : SecondCountableTopology (FiniteAdeleRing (𝓞 F) F) := by
  haveI := properSpace_adicCompletion F
  haveI := countable_heightOneSpectrum F
  exact secondCountable_restrictedProduct (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    fun _ ↦ Valued.isOpen_valuationSubring _
end GlobalTheory.AdelicUnitaryTop
