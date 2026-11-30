-- Prove2me | solution 1 for GlobalTheory.Cyc.CrysDeRham.isDR_of_isCrysOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:39:29.127038+00:00
-- url     : https://prove2.me/submissions/6e8ec0b4-1bbc-4da8-8560-9ddfea7ed7f8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_36.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfRestrictGaloisDescentStatement
import Definitions.hex_31.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalKsOfGood
import Theorems.hex_ef.hex_8d.Thm_GlobalTheory_Cyc_CrysDeRham_finiteDimensional_Ks_of_good
import Theorems.hex_c6.hex_b6.Thm_GlobalTheory_Cyc_CrysDeRham_apply_mem_Ks
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_Cyc_CrysDeRham_isDR_of_restrict
import Theorems.hex_3a.hex_6c.Thm_GlobalTheory_Cyc_isCrys_Ks_of_finrank
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_DeRhamDescent_isDR_of_restrict
import Theorems.hex_ea.hex_3a.Thm_GlobalTheory_LocalIntegers_goodO_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.CrysDeRham
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1600000
namespace GlobalTheory.Cyc.CrysDeRham
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc), adm7 D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; ∀ (T : LocLat S.G S.Qp S.LL S.O), IsCrysOn S S.W.GKs T → IsDR S.PD T.ρ := by
  intro D HW hF l _ K s LL h S T hT
  let E : FinExt l := ⟨Ks K s, finiteDimensional_Ks_of_good h⟩
  have hle : K.1 ≤ E.1 := h.2.2.1
  have h1 := isCrys_Ks_of_finrank l (D.loc l) K s LL _ ((HW l).W K s LL h) ((HW l).W_s K s LL h)
    E rfl hle T hT
  have h2 := (hF l E ↥LL.1 ↥(OL LL) (GlobalTheory.LocalIntegers.goodO_integers l LL)
    (restrictRep hle T)).2.2 h1
  exact isDR_of_restrict (D.loc l) hle (apply_mem_Ks K s) T h2
end GlobalTheory.Cyc.CrysDeRham
