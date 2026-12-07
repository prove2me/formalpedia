-- Prove2me | Theorems.hex_1b.hex_36.Thm_GlobalTheory_CompanionTheory_SingInt_ext_le
-- name    : GlobalTheory.CompanionTheory.SingInt.ext_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:54:44.153679+00:00
-- url     : https://prove2.me/theorems/1b36a91d-ecb8-55bf-9a82-40ddfcdd4f61
-- title:
--   Sing Int: ext le
-- statement:
--   The Sing Int construction uses the ext le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralDetSecondVectorFinite.lean#L156-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralDetSecondVectorFinite.lean#L156-L194

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
import Definitions.hex_80.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnModulusPowBall
import Definitions.hex_22.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedRegionDetPowLtTop
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_9f.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralDetSecondVectorFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SingInt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
open Classical

theorem GlobalTheory.CompanionTheory.SingInt.ext_le (R c t : ℝ) (r : Fin 2 → F) (b a : F) :
    Function.extend GlobalTheory.CompanionTheory.GJHaar.ch (GlobalTheory.CompanionTheory.GJHaar.rho * fT R c t) 0 (GlobalTheory.CompanionTheory.GJHaar.ent r b a) ≤
      if r 0 ∈ Bl F R ∧ r 1 ∈ Bl F R then
        ENNReal.ofReal (mx r ^ (-t)) * (Ib R a * (Ib R b * Pw (c - 1 - 1) (a * r 1 - b * r 0)))
      else 0 := by sorry
