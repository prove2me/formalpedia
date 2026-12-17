-- Prove2me | Theorems.hex_38.hex_cb.Thm_GlobalTheory_Mean4O_LnNSmooth_cInfAt_lnN
-- name    : GlobalTheory.Mean4O.LnNSmooth.cInfAt_lnN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:22:47.892933+00:00
-- url     : https://prove2.me/theorems/38cb9311-bd04-5ea3-8a2e-0adb97b814d1
-- title:
--   Ln NSmooth: c Inf At ln N
-- statement:
--   The Ln NSmooth construction uses the c Inf At ln N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormSmoothAtGenerator.lean#L17-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormSmoothAtGenerator.lean#L17-L45

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianLineBundleInduced
import Definitions.hex_2a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MSmoothAndSemiPosIff
import Definitions.hex_d4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsCInfOfPotential
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAdelicMetricDivisorRelation
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfDivisorRelation
import Definitions.hex_2e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedMetricLocalPotentialExists
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSmoothAtGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.LnNSmooth

theorem GlobalTheory.Mean4O.LnNSmooth.cInfAt_lnN : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (σ : F →+* ℂ) (Δ : Y.Dv) (m : (cxSt F).Met Y σ Δ), (cxSt F).mSmooth Y σ Δ m → ∀ (f : Y.Fn) (z0 : Pts Y σ), Δ.GeneratesAt (under z0) f → CInfAt (fun z => lnN m f z) z0 := by sorry
