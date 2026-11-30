-- Prove2me | Theorems.hex_45.hex_11.Thm_Formalism_WeaklyAdmissibleFiltrations_pht_galois
-- name    : Formalism.WeaklyAdmissibleFiltrations.pht_galois
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:55:03.292565+00:00
-- url     : https://prove2.me/theorems/4511826b-44d7-457b-8587-5c31a781ef3a
-- title:
--   Weakly Admissible Filtrations: pht galois
-- statement:
--   The Weakly Admissible Filtrations construction uses the pht galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WeaklyAdmissibleFiltrations/PhtGalois.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WeaklyAdmissibleFiltrations/PhtGalois.lean#L21-L23

import Definitions.hex_78.hex_4d.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Window
import Definitions.hex_c2.hex_04.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_JumpsPFilAntitoneOfLe
import Definitions.hex_bc.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_RankOne
import Definitions.hex_d9.hex_3e.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_ExwaFiltrationNegOneEqSpanSingle
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_e0.hex_98.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_TrivCrys
import Definitions.hex_b2.hex_5f.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_ExLattice
import Definitions.hex_de.hex_5d.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_ExistsPeriodRingDataHolds
import Definitions.hex_c7.hex_69.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_WachCol
import Definitions.hex_93.hex_65.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_LiftGal
import Definitions.hex_28.hex_29.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_NegJumps
import Definitions.hex_6d.hex_4b.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_DPotCrisStableAndExistsPotentiallyCrystallineDat
import Definitions.hex_39.hex_67.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_WindowCountIcoTelescope
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations

theorem Formalism.WeaklyAdmissibleFiltrations.pht_galois : CobF ∧ TorsFreeT ∧ CocyclesFunctorial ∧ ImFLe ∧ TrivCrys ∧ ExLattice ∧ ExPD ∧ WachCol := by sorry
