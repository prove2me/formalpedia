-- Prove2me | Theorems.hex_0d.hex_94.Thm_GlobalTheory_AdIsom_exists_orth_mix
-- name    : GlobalTheory.AdIsom.exists_orth_mix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:01:06.696414+00:00
-- url     : https://prove2.me/theorems/0d948031-3e27-5da6-8142-02fc1ef8ebc1
-- title:
--   Ad Isom: exists orth mix
-- statement:
--   The Ad Isom construction uses the exists orth mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGLOfIsVecBasisAt.lean#L198-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGLOfIsVecBasisAt.lean#L198-L219

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}

theorem GlobalTheory.AdIsom.exists_orth_mix {V : HSp D} (β₀ : GL (Fin V.rank) (EAf D)) (h₀ : gramOf V β₀ = 1) {S : Finset (Pl D.host.E)}
    (hS : IndefiniteRowSideFullHecke.FlatSpaceComponents.IsSplitSet S) (B : Pl D.host.E → Matrix (Fin V.rank) (Fin V.rank) (EAf D))
    (h : ∀ w ∈ S, IsVecBasisAt V w (B w)) :
    ∃ β : GL (Fin V.rank) (EAf D), gramOf V β = 1 ∧ (∀ w ∈ S, idem w • β.val = B w) ∧
      ∀ Q, Q ∉ S → cP Q ∉ S → idem Q • β.val = idem Q • β₀.val := by sorry
