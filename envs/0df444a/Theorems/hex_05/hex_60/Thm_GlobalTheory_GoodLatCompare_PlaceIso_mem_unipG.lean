-- Prove2me | Theorems.hex_05.hex_60.Thm_GlobalTheory_GoodLatCompare_PlaceIso_mem_unipG
-- name    : GlobalTheory.GoodLatCompare.PlaceIso.mem_unipG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:06:46.380155+00:00
-- url     : https://prove2.me/theorems/0560acf0-3299-5536-a9aa-1a6f689c9faf
-- title:
--   Place Iso: mem unip G
-- statement:
--   The Place Iso construction uses the mem unip G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCentralIdempotentOfGoodSeriesIdempotent.lean#L223-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCentralIdempotentOfGoodSeriesIdempotent.lean#L223-L228

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLatCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.UnipotentLatticeMembership
open GlobalTheory.GoodLatCompare.PlaceIso
variable {D : D7} {Pg : Finset (Pl D.host.E)} (P : PlaceIso D Pg) {LL : Type} [Field LL]

theorem GlobalTheory.GoodLatCompare.PlaceIso.mem_unipG (ψ : ∀ PP : Pl D.host.E, AddChar (kP PP) LL) (g : G0g D.nd) :
    g ∈ unipG D ↔ P.grp g ∈ (P0 Pg D.R.r ψ).conj.H := by sorry
