-- Prove2me | Theorems.hex_06.hex_98.Thm_GlobalTheory_BaseChangeExistsCompare_isSplitPl_of_two_mem
-- name    : GlobalTheory.BaseChangeExistsCompare.isSplitPl_of_two_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:28:27.92313+00:00
-- url     : https://prove2.me/theorems/06981e6f-26be-5623-a2a4-32e7bf7cdeae
-- title:
--   Base Change Exists Compare: is Split Pl of two mem
-- statement:
--   The Base Change Exists Compare construction uses the is Split Pl of two mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitPlOfTwoMem.lean#L171-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitPlOfTwoMem.lean#L171-L209

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
import Definitions.hex_67.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DefiniteFormInstances
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BaseChangeExistsCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Matrix
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.BaseChangeExistsCompare.isSplitPl_of_two_mem {R : Ranks} (H : Host R) (w : PlE H) (h2 : (2 : 𝓞 H.E) ∈ w.asIdeal) :
    IsSplitPl H w := by sorry
