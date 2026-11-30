-- Prove2me | solution 1 for GlobalTheory.EtaleSub.faithfullyFlat_RW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:34:09.926467+00:00
-- url     : https://prove2.me/submissions/cfbd720f-0e34-4b9d-9aca-eee791d07848

import Mathlib
import Definitions.hex_94.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExactOfTieLattice
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_9a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubOfMemSpan
import Definitions.hex_79.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FaithfullyFlatOfTie
import Theorems.hex_ae.hex_35.Thm_GlobalTheory_EtaleSub_faithfullyFlat_of_tie
import Theorems.hex_50.hex_18.Thm_GlobalTheory_EtaleSub_torsionFree_RW
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_44.hex_26.Thm_GlobalTheory_EtaleExact_sep_RW
import Theorems.hex_67.hex_31.Thm_GlobalTheory_Per_integers_completeDVR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.EtaleExact TensorProduct
open GlobalTheory GlobalTheory.EtaleSub
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.EtaleSub
theorem _root_.solution {P : LocPrime l} {AI : LocAinf l P} {H : LocHW l P} (E : LocFon l P AI H)
    (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) :
    letI := (E.E K s LL h).tie.ioE.toRingHom.toAlgebra
    Module.FaithfullyFlat (H.W K s LL h).EE (RW LL) := by
  obtain ⟨hdvr, -, h0, h1, -⟩ := GlobalTheory.Per.integers_completeDVR l LL
  have hp : (P.PD K).p = l := P.PD_p K
  exact faithfullyFlat_of_tie (E.E K s LL h).tie (by rw [hp]; exact h0) (by rw [hp]; exact h1)
    (by rw [hp]; exact sep_RW LL) (by rw [hp]; exact torsionFree_RW LL)
end GlobalTheory.EtaleSub
