-- Prove2me | solution 1 for GlobalTheory.NL.ExtClassKs.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:08:58.973821+00:00
-- url     : https://prove2.me/submissions/c2d61a11-f507-4186-9def-8b103dda9a3e

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPowerStatement
import Definitions.hex_d4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionIntegralCocycleAllPlacesStatement
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocLatV
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
import Definitions.hex_5f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryIffIsCrys
import Definitions.hex_60.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitVectorOfUnitFor
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_49.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fClassFromWachPair
import Theorems.hex_60.hex_42.Thm_GlobalTheory_NL_ExtClassKs_generic
import Theorems.hex_36.hex_cb.Thm_Formalism_MainNotions_LiftingTheory_gen_one_crys
import Theorems.hex_8a.hex_f4.Thm_GlobalTheory_CrysExtCrit_coboundary_iff_isCrys
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_Cyc_DictKs_algebraMap_RW_inj
import Theorems.hex_fa.hex_ef.Thm_GlobalTheory_Cyc_DictKs_dense_gen
import Theorems.hex_f0.hex_f8.Thm_GlobalTheory_Cyc_DictKs_generic
import Theorems.hex_ec.hex_ce.Thm_GlobalTheory_T_p8_of_cmpOf
import Theorems.hex_d4.hex_59.Thm_GlobalTheory_T_wachN_cokernel_killed_by_power


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.ExtClassKs
set_option maxHeartbeats 1600000
namespace GlobalTheory.NL.ExtClassKs
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → W.GKs = ⊤ → ∀ (M hh : Let K → ℕ), JumpsLet W T M hh → ∀ κ ∈ H1fIntegralCyclotomicLayer W T, ∃ (c : ℕ) (y z : W.DD T) (hyz : (y, z) ∈ W.divisibleCocycles T), y ∈ invN W T (W.Q ^ mx M) ∧ z ∈ aN W T W.X ∧ W.cl T ⟨(y, z), hyz⟩ = (l ^ c : ℕ) • κ := by
  intro D HW F Cm l _ K s LL h W E C T hT hGKs M hh hJ κ hκ
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  refine generic E (fun a b hab => Subtype.ext hab) (GlobalTheory.Cyc.DictKs.algebraMap_RW_inj LL)
    (GlobalTheory.Cyc.DictKs.dense_gen (D.loc l) (D.locA l) K s LL h _ ((HW l).W_s K s LL h)) T hGKs (mx M) l
    ?_ ?_ (GlobalTheory.T.p8_of_cmpOf D HW F Cm l K s LL h T M hh hT hJ) κ hκ
  · intro Y ι h1 h2 h3 x h4 c h5
    exact (GlobalTheory.CrysExtCrit.coboundary_iff_isCrys l (D.loc l) (D.locA l) (D.locT l) K LL T.V T.ρ Y.V Y.ρ ι
      h1 h2 h3 hT x h4 c h5).1
  · intro Y ι π hY hS
    exact (GlobalTheory.T.wachN_cokernel_killed_by_power D HW F Cm l K s LL h T Y _ ι π hT hY (Formalism.MainNotions.LiftingTheory.gen_one_crys _) hS).imp
      fun c hc z hz => (hc z hz).1
end GlobalTheory.NL.ExtClassKs
