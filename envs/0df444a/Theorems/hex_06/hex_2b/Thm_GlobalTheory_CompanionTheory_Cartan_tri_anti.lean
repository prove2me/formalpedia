-- Prove2me | Theorems.hex_06.hex_2b.Thm_GlobalTheory_CompanionTheory_Cartan_tri_anti
-- name    : GlobalTheory.CompanionTheory.Cartan.tri_anti
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:54:21.84223+00:00
-- url     : https://prove2.me/theorems/062bea55-11f3-5c73-9e40-17d002fa14f6
-- title:
--   Cartan: tri anti
-- statement:
--   The Cartan construction uses the tri anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BoundaryCreationAnticommutator.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BoundaryCreationAnticommutator.lean#L25-L32

import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_fb.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BoundaryCreationAnticommutator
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Cartan
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.Cartan.tri_anti (i j k e : Pos n) :
    (cre k * ann j * ann i * cre e + cre e * (cre k * ann j * ann i) : Module.End ℂ (Cn n V)) =
      (if i = e then cre k * ann j else 0) - (if j = e then cre k * ann i else 0) := by sorry
