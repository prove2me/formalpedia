-- Prove2me | Theorems.hex_36.hex_9c.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_fstA_coord_of_infPart
-- name    : Formalism.IndefR.Fin.LevelGroupLemmas.fstA_coord_of_infPart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:56:16.010495+00:00
-- url     : https://prove2.me/theorems/369cc8a4-6187-561e-8a8d-11edfdd38776
-- title:
--   Level Group Lemmas: fst A coord of inf Part
-- statement:
--   The Level Group Lemmas construction uses the fst A coord of inf Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FstACoordOfInfPart.lean#L92-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FstACoordOfInfPart.lean#L92-L110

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

theorem Formalism.IndefR.Fin.LevelGroupLemmas.fstA_coord_of_infPart {z : AE D} (hz : infPart D z = 0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι D.host.F D.host.E) (i : ι) :
    fstA D.host.F ((Algebra.TensorProduct.basis (AF D.host.F) b).repr z i) = 0 := by sorry
