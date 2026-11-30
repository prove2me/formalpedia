-- Prove2me | solution 1 for GlobalTheory.NonDegSquare.nonDeg_rawSelf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:52:49.098935+00:00
-- url     : https://prove2.me/submissions/2b4e17b2-5445-418a-a479-f826b56a07ab

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
import Theorems.hex_5f.hex_74.Thm_GlobalTheory_NonDegSquare_zc_inj
import Theorems.hex_24.hex_80.Thm_GlobalTheory_NonDegSquare_killCompl_formalGroupCocycleLinearTerm_column
import Theorems.hex_8b.hex_17.Thm_GlobalTheory_NonDegSquare_kill_cob
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ee.Thm_Formalism_L2_FormalSeriesBounds_RawChart_zero_mem
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_57.hex_28.Thm_GlobalTheory_RowLawSquare_formalAdd_eq
import Theorems.hex_df.hex_6e.Thm_GlobalTheory_RowLawSquare_intS_X
import Theorems.hex_f0.hex_db.Thm_GlobalTheory_RowLawSquare_intS_subst
import Theorems.hex_a6.hex_7d.Thm_GlobalTheory_RowLawSquare_zc_pt
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLawSquare ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.NonDegSquare
namespace GlobalTheory.NonDegSquare
theorem _root_.solution (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ)
    (Y : FBChart C V O dd) (d : ℕ) [NeZero d] (I0 : Type) [Fintype I0] (p : SelfData Y d I0) (hY : NDG Y) :
    NonDeg (Y.rawSelf p) V := by
  rintro γ hγ ⟨⟨col, i0⟩, hi0⟩ hadd ⟨b, hb, hcob⟩
  have hz : ∀ s : Fin 2, Zc (fun j => cvAt (X s) (γ j)) := fun s j =>
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _)
      (fun _ => constantCoeff_X _) (hγ j).1
  refine hY (fun i => γ (col, i)) (fun i => hγ _) ⟨i0, hi0⟩ (fun i μ h0 h1 => ?_)
    ⟨subst (inj col (pt C dd (0 : Fin 1))) b, intS_subst V (zc_inj col (zc_pt _)) (fun x => ?_) hb, fun μ => ?_⟩
  · have h := hadd (col, i) μ h0 h1
    rw [formalAdd_eq Y p (hz 0) (hz 1)] at h
    convert h using 4
    unfold law sb
    congr 1
    funext ⟨j, x⟩
    fin_cases j <;> rfl
  · unfold inj
    split_ifs
    · exact intS_X V _
    · exact (intSer V _).zero_mem
  · have h := hcob (Finsupp.embDomain (emb dd fun _ => col) μ)
    rwa [← coeff_killCompl, map_sub, killCompl_formalGroupCocycleLinearTerm_column, kill_cob] at h
end GlobalTheory.NonDegSquare
