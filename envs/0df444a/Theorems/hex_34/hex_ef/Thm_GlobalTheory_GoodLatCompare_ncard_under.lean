-- Prove2me | Theorems.hex_34.hex_ef.Thm_GlobalTheory_GoodLatCompare_ncard_under
-- name    : GlobalTheory.GoodLatCompare.ncard_under
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:05:30.24595+00:00
-- url     : https://prove2.me/theorems/34ef00ed-e26a-5669-93b1-323f9e8460bd
-- title:
--   Good Lat Compare: ncard under
-- statement:
--   The Good Lat Compare construction uses the ncard under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCentralIdempotentOfGoodSeriesIdempotent.lean#L267-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCentralIdempotentOfGoodSeriesIdempotent.lean#L267-L296

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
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
open scoped Pointwise
variable {D : D7}

theorem GlobalTheory.GoodLatCompare.ncard_under {k : Fin 2} {Q : HeightOneSpectrum (𝓞 D.host.K)}
    (hQ : ((D.host.g k : ℕ) : 𝓞 D.host.K) ∈ Q.asIdeal) :
    {PP : Pl D.host.E | PP.under (𝓞 D.host.K) = Q}.ncard = D.R.f := by sorry
