-- Prove2me | solution 1 for CVQKD.Purification.inputCanonical_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:45.746883+00:00
-- url     : https://prove2.me/submissions/08545eff-00c7-4ecf-bcec-533c442e6022

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_21.hex_ce.Def_CVQKD_Purification_CanonicalMarginals
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_77.hex_33.Def_CVQKD_Purification_PhysicalFlagProperties_GaussExt
import Definitions.hex_00.hex_f9.Def_CVQKD_Purification_PhysicalRecovery
import Definitions.hex_eb.hex_5c.Def_CVQKD_Purification_PhysicalRecoveryDefinitions
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Theorems.hex_a9.hex_03.Thm_CVQKD_Purification_canonicalVector_norm_sq

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open CVQKD
open CVQKD.Purification
open CVQKD.TraceClass CVQKD.Fock CVQKD.Resolution CVQKD.Invariant CVQKD.Operator Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n K : ℕ)
    (rho : TC (EveSpace (Occupation (ABModes n)) E)) (hr : rho.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) :
    ‖canonicalVector n K (inputMarginal n K rho)‖ ^ 2 = (trace rho).re := by
  rw [canonicalVector_norm_sq n K (inputMarginal_positive n K rho hr), inputMarginal_trace n K rho hs]
