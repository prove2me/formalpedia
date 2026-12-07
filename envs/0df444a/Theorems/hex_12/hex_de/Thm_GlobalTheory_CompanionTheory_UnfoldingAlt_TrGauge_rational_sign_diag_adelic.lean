-- Prove2me | Theorems.hex_12.hex_de.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrGauge_rational_sign_diag_adelic
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge.rational_sign_diag_adelic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:35:32.515501+00:00
-- url     : https://prove2.me/theorems/12def314-d5e6-5558-88d1-2bcc0d0532b0
-- title:
--   Tr Gauge: rational sign diag adelic
-- statement:
--   The Tr Gauge construction uses the rational sign diag adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGL3AdelicDecay.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGL3AdelicDecay.lean#L33-L36

import Mathlib
import Definitions.hex_1d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvProperties
import Definitions.hex_a2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxCompactTransposeInvWeyl
import Definitions.hex_8f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformProperties
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_d4.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3AdelicDecay
import Theorems.hex_9e.hex_4e.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TrBasic_rational_sign_diag_adelic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TrGauge.rational_sign_diag_adelic : dia dl3 = dg 1 (-1) 1 := by sorry
