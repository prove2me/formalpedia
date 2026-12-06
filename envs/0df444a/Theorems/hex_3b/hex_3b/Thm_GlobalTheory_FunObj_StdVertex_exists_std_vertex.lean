-- Prove2me | Theorems.hex_3b.hex_3b.Thm_GlobalTheory_FunObj_StdVertex_exists_std_vertex
-- name    : GlobalTheory.FunObj.StdVertex.exists_std_vertex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:16:01.448258+00:00
-- url     : https://prove2.me/theorems/3b3bc6ce-1eca-5216-8823-e0f8d7d04975
-- title:
--   Std Vertex: exists std vertex
-- statement:
--   The Std Vertex construction uses the exists std vertex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalBasisSplitSupportedAdelicPoint.lean#L21-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalBasisSplitSupportedAdelicPoint.lean#L21-L71

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_35.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalBasisDefiniteHermitianSpaceStatement
import Definitions.hex_95.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryMovesSelfDualLatticeStatement
import Definitions.hex_c5.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentSupportHermitianDecompositionStatement
import Definitions.hex_04.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryConjSplitSupportedFiniteAdelicPoiStatement
import Definitions.hex_fb.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedLatticeColumnLatticeMulIffStatement
import Definitions.hex_b6.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalBasisSplitSupportedAdelicPoint
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.StdVertex
set_option maxHeartbeats 6000000

theorem GlobalTheory.FunObj.StdVertex.exists_std_vertex : ∀ (D : D7) (V : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)), V.SigOK →
    (∀ τ, V.sig τ = (V.rank, 0)) → IsSelfDualC V Λ → ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
    ∃ (fr : GL (Fin V.rank) D.host.E) (u : GfC V),
      Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) fr.1 * V.gram * fr.1 = 1 ∧
      (∃ (P : Finset (Pl D.host.E)) (e : AE D), IsIdemSum e P ∧ SuppAt e V u.1 ∧ ∀ w ∈ P, Off S w) ∧
      ∀ v, v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (colLat fr) ↔
        (Formalism.IndefR.Lev.finE V u.1).1 *ᵥ v ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ := by sorry
