-- Prove2me | Theorems.hex_2d.hex_dd.Thm_GlobalTheory_T_mem_maximalIdeal_OL_iff_norm_lt_one
-- name    : GlobalTheory.T.mem_maximalIdeal_OL_iff_norm_lt_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:39:30.51896+00:00
-- url     : https://prove2.me/theorems/2ddd9ea6-bc40-5103-aa9d-5fa0ea82fd9d
-- title:
--   T: mem maximal Ideal OL iff norm lt one
-- statement:
--   The T construction uses the mem maximal Ideal OL iff norm lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMaximalIdealIffNormLtOneStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMaximalIdealIffNormLtOneStatement.lean#L9-L10

import Mathlib
import Definitions.hex_6c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaximalIdealIffNormLtOne
import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_d3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaximalIdealIffNormLtOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.GalChar Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.HeckeGal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_maximalIdeal_OL_iff_norm_lt_one : ∀ (l : ℕ) [Fact l.Prime] (K : Loc.FinExt l) [IsLocalRing ↥(Loc.OL K)] (y : ↥(Loc.OL K)), y ∈ IsLocalRing.maximalIdeal ↥(Loc.OL K) ↔ ‖((y : ↥K.1) : PadicAlgCl l)‖ < 1 := by sorry
