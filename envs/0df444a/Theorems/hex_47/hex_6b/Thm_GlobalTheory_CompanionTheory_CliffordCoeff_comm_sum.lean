-- Prove2me | Theorems.hex_47.hex_6b.Thm_GlobalTheory_CompanionTheory_CliffordCoeff_comm_sum
-- name    : GlobalTheory.CompanionTheory.CliffordCoeff.comm_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:54:14.935315+00:00
-- url     : https://prove2.me/theorems/476bbc4c-a8d4-5e69-b0f0-aea2c0368f5a
-- title:
--   Clifford Coeff: comm sum
-- statement:
--   The Clifford Coeff construction uses the comm sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CanonicalAnticommutationRelationsConsequence.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CanonicalAnticommutationRelationsConsequence.lean#L29-L33

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_e1.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CliffordCoeff
variable {R : Type} [Ring R]

theorem GlobalTheory.CompanionTheory.CliffordCoeff.comm_sum {ι : Type} [Fintype ι] (u v : ι → R) (x : R) :
    (∑ r, u r * v r) * x - x * (∑ r, u r * v r)
      = ∑ r, (u r * (v r * x + x * v r) - (u r * x + x * u r) * v r) := by sorry
