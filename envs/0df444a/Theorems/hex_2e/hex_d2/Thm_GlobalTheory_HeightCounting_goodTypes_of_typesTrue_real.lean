-- Prove2me | Theorems.hex_2e.hex_d2.Thm_GlobalTheory_HeightCounting_goodTypes_of_typesTrue_real
-- name    : GlobalTheory.HeightCounting.goodTypes_of_typesTrue_real
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:14.892947+00:00
-- url     : https://prove2.me/theorems/2ed27588-c699-519b-9b0d-d6d9897821b2
-- title:
--   Height Counting: good Types of types True real
-- statement:
--   The Height Counting construction uses the good Types of types True real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodTypesOfTypesTrueReal.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodTypesOfTypesTrueReal.lean#L8-L9

import Definitions.hex_df.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CommutingLevelOperators
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_11.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodTypesOfTypesTrue
import Definitions.hex_5c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTypesOfTypesTrueReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Host Formalism.IndefR Formalism.IndefR.Links NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.HeightCounting

theorem GlobalTheory.HeightCounting.goodTypes_of_typesTrue_real : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → GlobalTheory.Mem.Top.TypesTrue D.ntypes R.C.P R.C.W → GlobalTheory.IndefiniteRowSideFullHecke.CommutingLevelOperators.GoodTypes R := by sorry
