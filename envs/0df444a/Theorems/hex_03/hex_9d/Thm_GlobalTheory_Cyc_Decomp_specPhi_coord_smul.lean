-- Prove2me | Theorems.hex_03.hex_9d.Thm_GlobalTheory_Cyc_Decomp_specPhi_coord_smul
-- name    : GlobalTheory.Cyc.Decomp.specPhi_coord_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:29:17.226179+00:00
-- url     : https://prove2.me/theorems/039dfbd3-a928-53c4-aa13-48e32bfe28d8
-- title:
--   Decomp: spec Phi coord smul
-- statement:
--   The Decomp construction uses the spec Phi coord smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAinfTensorLatticeSpecialisation.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAinfTensorLatticeSpecialisation.lean#L25-L37

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_1d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OcTensorCoeffActionMatrixMultiplicative
import Definitions.hex_9c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfTensorLatticeSpecialisation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Decomp
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct

theorem GlobalTheory.Cyc.Decomp.specPhi_coord_smul {Z O N C : Type} [CommRing Z] [CommRing O] [Algebra Z O] [AddCommGroup N]
    [Module O N] [Module Z N] (hs : ∀ (x : Z) (t : N), x • t = algebraMap Z O x • t) [CommRing C]
    (φ : Z →+* C) {d : ℕ} (b : Module.Basis (Fin d) Z N) (a : O)
    (U : Matrix (Fin d) (Fin d) C) (hU : ∀ i j, U i j = φ (b.repr (a • b j) i)) (t : N) :
    (fun i => φ (b.repr (a • t) i)) = U.mulVec (fun i => φ (b.repr t i)) := by sorry
