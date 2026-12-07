-- Prove2me | Theorems.hex_2c.hex_c4.Thm_GlobalTheory_PMon_FromMat_matRep_apply
-- name    : GlobalTheory.PMon.FromMat.matRep_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:53:40.021276+00:00
-- url     : https://prove2.me/theorems/2cc44102-7a3d-5734-8fd4-bb81566bb17b
-- title:
--   From Mat: mat Rep apply
-- statement:
--   The From Mat construction uses the mat Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamPotSemistableOfMatrixMonodromy.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamPotSemistableOfMatrixMonodromy.lean#L26-L28

import Mathlib
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_17.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicAdmissibleSemistable
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvertibleDeRhamPeriodMatrixOfIsDRStatement
import Definitions.hex_a7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemistableOfInvertiblePeriodMatrixSemistableRiStatement
import Definitions.hex_a8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPotentiallySemistableOfSemistableRestrictStatement
import Definitions.hex_45.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPotSemistableOfMatrixMonodromy
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.FromMat
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {V : Type} [AddCommGroup V] [Module ℚ_[l] V]
  {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.PMon.FromMat.matRep_apply (b : Module.Basis n ℚ_[l] V) (ρ : Representation ℚ_[l] ↥(GK K) V) (g : ↥(GK K)) (i j : n) :
    (matRep b ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)) i j = algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) (b.repr (ρ g (b j)) i) := by sorry
