-- Prove2me | Theorems.hex_2c.hex_25.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_int_of_rf
-- name    : Formalism.IndefR.Fin.LevelGroupLemmas.Lat.int_of_rf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:48:04.983848+00:00
-- url     : https://prove2.me/theorems/2c25d6a9-efd3-538f-b7b6-9abcc53c05be
-- title:
--   Lat: int of rf
-- statement:
--   The Lat construction uses the int of rf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/InfPartOfSplitIdem.lean#L928-L938
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/InfPartOfSplitIdem.lean#L928-L938

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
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
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
variable {S T ΛS ΛT}

theorem Formalism.IndefR.Fin.LevelGroupLemmas.Lat.int_of_rf (PP : Formalism.L2.DIV.Pl D.host.E) {z : EAf D} (hz : z ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) (m : ℕ)
    (hm : ((m : 𝓞 D.host.E)) ∈ PP.asIdeal) :
    Formalism.L2.DIV.resS D.host.F PP ⟨m • z, by rw [nsmul_eq_mul]; exact mul_mem (natCast_mem _ m) hz⟩ = 0 := by sorry
