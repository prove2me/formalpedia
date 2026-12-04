-- Prove2me | Theorems.hex_26.hex_57.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_tendsto_GA
-- name    : Formalism.IndefR.Fin.LevelGroupLemmas.tendsto_GA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:56:28.579436+00:00
-- url     : https://prove2.me/theorems/2657e093-e76c-5c18-838b-d61acd33d3b1
-- title:
--   Level Group Lemmas: tendsto GA
-- statement:
--   The Level Group Lemmas construction uses the tendsto GA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FstACoordOfInfPart.lean#L134-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FstACoordOfInfPart.lean#L134-L150

import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_33.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TendstoCut
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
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
variable {D : D7}

theorem Formalism.IndefR.Fin.LevelGroupLemmas.tendsto_GA {V : HSp D} {ι : Type*} {l : Filter ι} (k : ι → GA D V) (g : GA D V)
    (h1 : ∀ i j, Tendsto (fun a => Formalism.L2.Theta.mt V (k a) i j) l (𝓝 (Formalism.L2.Theta.mt V g i j)))
    (h2 : ∀ i j, Tendsto (fun a => Formalism.L2.Theta.mt V (k a)⁻¹ i j) l (𝓝 (Formalism.L2.Theta.mt V g⁻¹ i j))) :
    Tendsto k l (𝓝 g) := by sorry
