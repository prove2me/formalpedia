-- Prove2me | Theorems.hex_15.hex_de.Thm_Formalism_MainNotions_G_Joints_decSys_of
-- name    : Formalism.MainNotions.G.Joints.decSys_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:44:16.342203+00:00
-- url     : https://prove2.me/theorems/15de6c5a-57b4-5593-a6df-5edfc57d518c
-- title:
--   Joints: dec Sys of
-- statement:
--   The Joints construction uses the dec Sys of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1560-L1567
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1560-L1567

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r] (LL : Letters ι) (S : Set ι)
variable {e : (Fin r → ℤ) → Module.End K (MvPolynomial (ι × Fin r) K)}

theorem Formalism.MainNotions.G.Joints.decSys_of (he : ∀ mu, IsIsoProj (glOps K r LL S) mu (e mu))
    (hs : ∀ G : MvPolynomial (ι × Fin r) K, ∃ T : Finset (Fin r → ℤ),
      G = ∑ mu ∈ T, e mu G ∧ ∀ mu, e mu G ∈ isoSub (glOps K r LL S) mu) :
    DecSys (fun mu => isoSub (glOps K r LL S) mu) e := by sorry
