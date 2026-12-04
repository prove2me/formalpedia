-- Prove2me | Theorems.hex_1c.hex_e7.Thm_GlobalTheory_SplitAnnihilator_continuous_singleV
-- name    : GlobalTheory.SplitAnnihilator.continuous_singleV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:13:18.276727+00:00
-- url     : https://prove2.me/theorems/1ce7e22e-0cbb-5254-b70c-0876904936a2
-- title:
--   Split Annihilator: continuous single V
-- statement:
--   The Split Annihilator construction uses the continuous single V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceAnnihilatorRelativelyCompact.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceAnnihilatorRelativelyCompact.lean#L18-L30

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct RestrictedProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitAnnihilator
open GlobalTheory.IdemModTwo
open Classical

theorem GlobalTheory.SplitAnnihilator.continuous_singleV (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (singleV F v) := by sorry
