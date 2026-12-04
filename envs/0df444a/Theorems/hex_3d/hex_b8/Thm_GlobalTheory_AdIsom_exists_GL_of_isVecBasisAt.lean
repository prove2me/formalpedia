-- Prove2me | Theorems.hex_3d.hex_b8.Thm_GlobalTheory_AdIsom_exists_GL_of_isVecBasisAt
-- name    : GlobalTheory.AdIsom.exists_GL_of_isVecBasisAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:26:05.070706+00:00
-- url     : https://prove2.me/theorems/3db8203a-350f-598d-bcde-f684703ab57f
-- title:
--   Ad Isom: exists GL of is Vec Basis At
-- statement:
--   The Ad Isom construction uses the exists GL of is Vec Basis At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGLOfIsVecBasisAt.lean#L179-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGLOfIsVecBasisAt.lean#L179-L193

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

theorem GlobalTheory.AdIsom.exists_GL_of_isVecBasisAt {V : HSp D} (S : Finset (Pl D.host.E))
    (B : Pl D.host.E → Matrix (Fin V.rank) (Fin V.rank) (EAf D)) (h : ∀ w ∈ S, IsVecBasisAt V w (B w)) :
    ∃ M : GL (Fin V.rank) (EAf D), ∀ w ∈ S, idem w • M.val = B w := by sorry
