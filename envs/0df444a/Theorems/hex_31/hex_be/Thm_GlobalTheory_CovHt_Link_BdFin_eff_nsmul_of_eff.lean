-- Prove2me | Theorems.hex_31.hex_be.Thm_GlobalTheory_CovHt_Link_BdFin_eff_nsmul_of_eff
-- name    : GlobalTheory.CovHt.Link.BdFin.eff_nsmul_of_eff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:32:56.962501+00:00
-- url     : https://prove2.me/theorems/31bef727-0d27-5da8-94a5-bf76953d35d8
-- title:
--   Bd Fin: eff nsmul of eff
-- statement:
--   The Bd Fin construction uses the eff nsmul of eff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedFiniteNormAlmostAll.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedFiniteNormAlmostAll.lean#L128-L131

import Mathlib
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QDivBdQ
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_38.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleModelsOfHtBound
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
import Definitions.hex_64.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedFiniteNormAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link
open GlobalTheory.LineNorm GlobalTheory.CovHt.Link.BdFin

theorem GlobalTheory.CovHt.Link.BdFin.eff_nsmul_of_eff {F : Type} [Field F] {Y : Var F} {Δ : Y.Dv} (h : Δ.Eff) (m : ℕ) : (m • Δ).Eff := by sorry
