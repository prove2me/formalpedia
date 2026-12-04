-- Prove2me | Theorems.hex_15.hex_9a.Thm_GlobalTheory_CompanionTheory_CuspTransfer_coe_rationalGLOne_mem_latticeGL
-- name    : GlobalTheory.CompanionTheory.CuspTransfer.coe_rationalGLOne_mem_latticeGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:17:17.683345+00:00
-- url     : https://prove2.me/theorems/159ac874-71b0-5408-91de-bd4ccf0c7856
-- title:
--   Cusp Transfer: coe rational GLOne mem lattice GL
-- statement:
--   The Cusp Transfer construction uses the coe rational GLOne mem lattice GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainSplitCentreProduct.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainSplitCentreProduct.lean#L19-L23

import Mathlib
import Definitions.hex_f4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousResQ
import Definitions.hex_dd.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicGLNormOneSplitStatement
import Definitions.hex_12.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureNormOneProductStatement
import Definitions.hex_c2.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainSplitCentreProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.CompanionTheory.CuspTransfer
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspTransfer
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.CuspTransfer.coe_rationalGLOne_mem_latticeGL (δ : rationalGLOne E a) :
    ((δ : normOneGL E a) : GA E a) ∈ latticeGL E a := by sorry
