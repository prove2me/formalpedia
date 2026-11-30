-- Prove2me | Theorems.hex_45.hex_cc.Thm_GroundTheory_BlockD_adeleOfParts_posIdele
-- name    : GroundTheory.BlockD.adeleOfParts_posIdele
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:45:38.473124+00:00
-- url     : https://prove2.me/theorems/45cc6f00-e4cf-5fa7-805a-0f6910900f2b
-- title:
--   Block D: adele Of Parts pos Idele
-- statement:
--   The Block D construction uses the adele Of Parts pos Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/ClassicalIdeles/ExistsPosBoundsOfIsCompact.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/ClassicalIdeles/ExistsPosBoundsOfIsCompact.lean#L91-L97

import Mathlib
import Definitions.hex_ee.hex_4a.Def_Formalism_UnipotentAdelicQuotients_SiegelSetsSL2Adelic
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_be.hex_c3.Def_GroundTheory_IdeleRoots_ClassicalIdeles_ExistsPosBoundsOfIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GroundTheory GroundTheory.BlockD
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.BlockD.adeleOfParts_posIdele {F : Type} [Field F] [NumberField F] (ρ : ℝ) (hρ : 0 < ρ) :
    Formalism.D.adeleOfParts F (((posIdele ρ hρ : IdeleGroup F) : 𝔸[F]).1) 1 =
      ((posIdele ρ hρ : IdeleGroup F) : 𝔸[F]) := by sorry
