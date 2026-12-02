-- Prove2me | solution 1 for GlobalTheory.T.TruncatedDerivation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:39:01.479354+00:00
-- url     : https://prove2.me/submissions/64ed9825-a3b2-48ab-b0d9-b7a029d3887d

import Mathlib
import Definitions.hex_30.hex_6d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TruncatedDerivation
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_fd.hex_0c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TruncatedDerivationStatement
import Theorems.hex_a3.hex_fd.Thm_GlobalTheory_CompanionTheory_CutDeriv_cutDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Bmu
set_option maxHeartbeats 1000000
theorem solution : CutDer := by
  first
  | exact GlobalTheory.CompanionTheory.CutDeriv.cutDer
  | (intros; exact GlobalTheory.CompanionTheory.CutDeriv.cutDer)
  | (apply GlobalTheory.CompanionTheory.CutDeriv.cutDer <;> first | assumption | infer_instance)
