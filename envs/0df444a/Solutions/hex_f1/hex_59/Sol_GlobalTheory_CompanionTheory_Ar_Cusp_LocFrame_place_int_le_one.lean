-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.place_int_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:12:45.327426+00:00
-- url     : https://prove2.me/submissions/17f47ce1-3f9e-4aaf-bd37-bd70688b8753

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Theorems.hex_17.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_place_le_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
theorem _root_.solution (v : FinitePlace L) (r : 𝓞 L) : v (r : L) ≤ 1 := by
  rw [place_le_one_iff]
  exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ r
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
