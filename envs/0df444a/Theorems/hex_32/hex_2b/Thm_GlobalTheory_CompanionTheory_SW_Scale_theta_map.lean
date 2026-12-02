-- Prove2me | Theorems.hex_32.hex_2b.Thm_GlobalTheory_CompanionTheory_SW_Scale_theta_map
-- name    : GlobalTheory.CompanionTheory.SW.Scale.theta_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:08:19.941151+00:00
-- url     : https://prove2.me/theorems/322b7f22-9c3c-5d47-a204-292c0ec423bf
-- title:
--   Scale: theta map
-- statement:
--   The Scale construction uses the theta map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SiegelWeilMeasureOfCongruentTarget.lean#L167-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SiegelWeilMeasureOfCongruentTarget.lean#L167-L207

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_e5.hex_04.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeStableAlmostEverywhere
import Definitions.hex_fe.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureTransportStatement
import Definitions.hex_3a.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresSupportStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_ae.hex_41.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatrixEulerProductStatement
import Definitions.hex_75.hex_14.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RightMultiplicationEulerProductStatement
import Definitions.hex_1b.hex_3c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramRightMulActionLawsStatement
import Definitions.hex_72.hex_7a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelMeanValueNonnegativeStatement
import Definitions.hex_7d.hex_f3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitProductClosurePropertiesStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_9f.hex_47.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentTarget
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_e6.hex_22.Thm_Reformulated_AutPerF_AinfInv_theta_map
import Theorems.hex_ec.hex_5f.Thm_Reformulated_AutPerF_Ainf_theta_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Scale
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SW.Scale.theta_map (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (hJ : IsHermND σ J) (μ : Measure (HA (AF F) σ J)) (𝓕 : Set (HA (AF F) σ J))
    (hH : IsHaarH F E σ M J μ) (hF : IsFDH F E σ M J μ 𝓕) {n : ℕ}
    (G H T T' : Matrix (Fin n) (Fin n) E) (hGH : G * H = 1) (hHG : H * G = 1)
    (h1 : cT (σ : E →+* E) H * T' * H = T) (h2 : cT (σ : E →+* E) G * T * G = T')
    (he : Measurable fun X : Fin n → Fin M → AF F ⊗[F] E =>
      rmul (AF F) X (H.map (inclR (F := F) (AF F)))) :
    (thetaMeas σ J μ 𝓕 {X : Fin n → Fin M → E | gramE σ J X = T'}).map
        (fun X => rmul (AF F) X (H.map (inclR (F := F) (AF F)))) =
      thetaMeas σ J μ 𝓕 {X : Fin n → Fin M → E | gramE σ J X = T} := by sorry
