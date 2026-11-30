-- Prove2me | Theorems.hex_06.hex_47.Thm_Formalism_MainNotions_LatticeVariant_proj_PqTw
-- name    : Formalism.MainNotions.LatticeVariant.proj_PqTw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:29:55.566563+00:00
-- url     : https://prove2.me/theorems/064738a3-e036-4172-ab78-09b470925a15
-- title:
--   Lattice Variant: proj Pq Tw
-- statement:
--   The Lattice Variant construction uses the proj Pq Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L491-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L491-L502

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (Y : NExp D.R D.host D.what₂ D.LL0 N X)

theorem Formalism.MainNotions.LatticeVariant.proj_PqTw (i : X.Tw) (j : ℕ) (b : Bool) {Q' Q : Finset (PlE D.host)} (h : Q' ⊆ Q) (M : ℕ)
    (P : PlE D.host) (γ : DelQM D.host (X.l i) Q M) (w : Y.Fm i j b ⊗[X.O i] LamO X i Q M) :
    (projA i h M).toLinearMap.lTensor (Y.Fm i j b) (PqTw Y i j b Q M P γ w) =
      PqTw Y i j b Q' M P (resD (X.l i) h M γ) ((projA i h M).toLinearMap.lTensor (Y.Fm i j b) w) := by sorry
