-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.tendsto_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:56:57.770258+00:00
-- url     : https://prove2.me/submissions/b11db60c-9736-4e73-aac1-b3b98e8918b8

import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_33.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TendstoCut
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Theorems.hex_16.hex_2a.Thm_UpperTheory_Reformulated_B_Qi11_tendsto_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Filter Topology Classical
open scoped TensorProduct
open Formalism.IndefR.Datum
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution (y : Af F) : Tendsto (fun A : Finset (HeightOneSpectrum (𝓞 F)) => (1 - sglS A) * y) atTop (𝓝 0) :=
  _root_.UpperTheory.Reformulated.B.Qi11.tendsto_fin y
end Formalism.IndefR.Fin.LevelGroupLemmas
