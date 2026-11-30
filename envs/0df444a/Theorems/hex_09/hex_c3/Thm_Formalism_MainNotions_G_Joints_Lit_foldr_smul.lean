-- Prove2me | Theorems.hex_09.hex_c3.Thm_Formalism_MainNotions_G_Joints_Lit_foldr_smul
-- name    : Formalism.MainNotions.G.Joints.Lit.foldr_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:32:54.077025+00:00
-- url     : https://prove2.me/theorems/09c36dd5-6aca-5aab-995d-74fa582f4fd8
-- title:
--   Lit: foldr smul
-- statement:
--   The Lit construction uses the foldr smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/JointsLit.lean#L245-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/JointsLit.lean#L245-L251

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
import Definitions.hex_b1.hex_ce.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_FinalP
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Formalism.MainNotions.G
open Formalism.BasicNotions Formalism.MainNotions.G IsDedekindDomain NumberField Formalism.MainNotions.G.LatticeSystems
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.Lit
variable {D : D7}

theorem Formalism.MainNotions.G.Joints.Lit.foldr_smul {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (f : ι → M →ₗ[R] M) (k : ℕ)
    (l : List ι) (a : R) (x : M) :
    (l.map (fun i => (⇑(f i))^[k])).foldr (fun g h => g ∘ h) id (a • x) =
      a • (l.map (fun i => (⇑(f i))^[k])).foldr (fun g h => g ∘ h) id x := by sorry
