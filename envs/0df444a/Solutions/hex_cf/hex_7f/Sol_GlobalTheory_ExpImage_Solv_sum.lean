-- Prove2me | solution 1 for GlobalTheory.ExpImage.Solv.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:01:28.875761+00:00
-- url     : https://prove2.me/submissions/c599156c-33c5-4b24-905d-ce098312dcdf

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpImage
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
variable {AI} {K : FinExt l}
variable {s : ℕ} {g : GQ l} {U : ℤ_[l]}
namespace GlobalTheory.ExpImage
namespace Solv
theorem _root_.solution {ι : Type} (T : Finset ι) (q : ι → Ainf l) (h : ∀ i ∈ T, Solv AI K s g U (q i)) :
    Solv AI K s g U (∑ i ∈ T, q i) :=
  Finset.sum_induction q _ (fun _ _ => Solv.add) Solv.zero h
end Solv
end GlobalTheory.ExpImage
