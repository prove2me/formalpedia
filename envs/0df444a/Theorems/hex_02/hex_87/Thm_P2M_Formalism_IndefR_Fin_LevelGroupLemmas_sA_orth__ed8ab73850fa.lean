-- Prove2me | Theorems.hex_02.hex_87.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_sA_orth__ed8ab73850fa
-- name    : P2M_Formalism_IndefR_Fin_LevelGroupLemmas_sA_orth__ed8ab73850fa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:13.920538+00:00
-- url     : https://prove2.me/theorems/02879af9-a3dc-5e3b-a9e5-8a7a2444ae7b
-- title:
--   P2 M Formalism Indef R Fin Level Group Lemmas s A orth  ed8ab73850fa: P2 M Formalism Indef R Fin Level Group Lemmas s A orth  ed8ab73850fa
-- statement:
--   The P2 M Formalism Indef R Fin Level Group Lemmas s A orth  ed8ab73850fa construction uses the P2 M Formalism Indef R Fin Level Group Lemmas s A orth  ed8ab73850fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LawStep.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LawStep.lean#L25-L27

import Definitions.hex_d8.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AlgebraMapAEEqZero
import Definitions.hex_1d.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_RestrictedBlockMemBlockTriangular
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_af.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitOrInertP
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceFinal
import Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
import Definitions.hex_77.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLinF
import Definitions.hex_b9.hex_0b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LawStep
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
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
open Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_IndefR_Fin_LevelGroupLemmas_sA_orth__ed8ab73850fa {v w : HeightOneSpectrum (𝓞 D.host.F)} (h : v ≠ w) :
    sA v (1 : v.adicCompletion D.host.F) * sA w (1 : w.adicCompletion D.host.F) = 0 := by sorry

alias «Formalism».«IndefR».«Fin».«LevelGroupLemmas».«sA_orth'» := P2M_Formalism_IndefR_Fin_LevelGroupLemmas_sA_orth__ed8ab73850fa
