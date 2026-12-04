-- Prove2me | Theorems.hex_32.hex_d6.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_isHaarOn_map_cjE
-- name    : CompanionTheory.D.Upq.BesselFunctionalConstruction.isHaarOn_map_cjE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:15:04.26067+00:00
-- url     : https://prove2.me/theorems/32d63749-67c9-5cf9-b170-c469d12cb9ba
-- title:
--   Bessel Functional Construction: is Haar On map cj E
-- statement:
--   The Bessel Functional Construction construction uses the is Haar On map cj E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/FinalC.lean#L63-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/BesselOrbitConvolutions/FinalC.lean#L63-L80

import Definitions.hex_16.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_TorusMovesCharacter
import Definitions.hex_76.hex_e8.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_DDFormC
import Definitions.hex_17.hex_1c.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_AtFormC
import Definitions.hex_34.hex_9e.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_AtFormAdmC
import Definitions.hex_35.hex_cf.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_JacquetFunctionalNormalization
import Definitions.hex_6d.hex_35.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_ModExists
import Definitions.hex_9a.hex_a8.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_FinalC
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.BesselFunctionalConstruction
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.S3dx6
variable {k r : ℕ}

theorem CompanionTheory.D.Upq.BesselFunctionalConstruction.isHaarOn_map_cjE {b : Mx k r} (hb : b ∈ UH (Hpk k r)) {N : Set (Mx k r)}
    (hN : ∀ m ∈ N, b * m * b⁻¹ ∈ N ∧ b⁻¹ * m * b ∈ N) {μ : Measure (Mt k r)}
    (hμ : PI.BesselPeriodGGP.IsHaarOn N μ) : PI.BesselPeriodGGP.IsHaarOn N (μ.map (cjE hb)) := by sorry
