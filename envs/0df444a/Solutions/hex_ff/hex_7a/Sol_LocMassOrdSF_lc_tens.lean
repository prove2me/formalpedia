-- Prove2me | solution 1 for LocMassOrdSF.lc_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:37:14.617747+00:00
-- url     : https://prove2.me/submissions/1bae03e3-3694-4fdb-8cd0-ee2c8bc01dbf

import Definitions.hex_f5.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_Development
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Theorems.hex_b1.hex_97.Thm_LocMassOrdSF_exists_homeomorph_tens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdSF
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
variable (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
attribute [local instance] isModTop_tens
attribute [local instance] isTopRing_tens
namespace LocMassOrdSF
theorem _root_.solution [LocallyCompactSpace R] [T2Space R] : LocallyCompactSpace (R ⊗[F] E) := by
  obtain ⟨ι, hι, ⟨h⟩⟩ := exists_homeomorph_tens (F := F) (E := E) R
  exact h.isClosedEmbedding.locallyCompactSpace
end LocMassOrdSF
