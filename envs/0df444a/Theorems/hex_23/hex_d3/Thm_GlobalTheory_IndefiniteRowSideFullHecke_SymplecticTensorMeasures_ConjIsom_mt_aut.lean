-- Prove2me | Theorems.hex_23.hex_d3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_ConjIsom_mt_aut
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures.ConjIsom.mt_aut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:07:13.471262+00:00
-- url     : https://prove2.me/theorems/23d3aefd-72ce-51c2-80f2-26f93c9693ab
-- title:
--   Conj Isom: mt aut
-- statement:
--   The Conj Isom construction uses the mt aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/SymplecticTensorMeasures.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/SymplecticTensorMeasures.lean#L89-L90

import Mathlib
import Definitions.hex_57.hex_16.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedKfin
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_55.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SymplecticTensorMeasures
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
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures.ConjIsom
variable {V : HSp D} (s : ConjIsom V)

theorem GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures.ConjIsom.mt_aut (g : GA D V) : mt V (s.aut g) =
    s.PA.val * cM (mt V g) * (s.PA⁻¹).val := by sorry
