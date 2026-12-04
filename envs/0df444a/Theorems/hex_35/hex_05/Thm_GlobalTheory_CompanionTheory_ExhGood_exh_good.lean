-- Prove2me | Theorems.hex_35.hex_05.Thm_GlobalTheory_CompanionTheory_ExhGood_exh_good
-- name    : GlobalTheory.CompanionTheory.ExhGood.exh_good
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:45:26.300164+00:00
-- url     : https://prove2.me/theorems/350568d9-8c64-5d30-abca-e9d5288e099a
-- title:
--   Exh Good: exh good
-- statement:
--   The Exh Good construction uses the exh good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOrderedFormSnoc.lean#L74-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOrderedFormSnoc.lean#L74-L108

import Mathlib
import Definitions.hex_8d.hex_67.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyExhaustion_PropsExh
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_9a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOrderedFormSnoc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExhGood
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.ExhGood.exh_good [CharZero k] (HS : GlobalTheory.Published.StandardCosocleGL) (HL : LSocleGL k) (x : IrrGL k) (y : Fin 2 → IrrGL k)
    (hd : ∑ a, (y a).1 = x.1) (hc : (y 0).IsCusp) (𝔫 : Multiset (Segment k)) (hn : IsL 𝔫 (y 1).rep)
    (hp : ∀ Δ ∈ 𝔫, ¬ Δ.Precedes (Segment.single (y 0) hc))
    (hf : ∃ f : x.rep.IntertwiningMap (prodIrr y hd), Function.Injective f) :
    IsL (𝔫 + {Segment.single (y 0) hc}) x.rep := by sorry
