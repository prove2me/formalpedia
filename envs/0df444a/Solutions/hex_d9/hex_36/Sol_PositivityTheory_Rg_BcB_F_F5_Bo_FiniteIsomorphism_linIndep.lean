-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F5.Bo.FiniteIsomorphism.linIndep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:54.535669+00:00
-- url     : https://prove2.me/submissions/de8103d5-301d-41b3-acc4-b034f9b07db5

import Definitions.hex_32.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FinDiscNOf
import Definitions.hex_8e.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_ContinuousAdmissibleReps_AdmissibleDiscreteSpaces
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_1c.hex_82.Def_PositivityTheory_AutomorphicForms_PublishedInputs_BorelInjectivity_EquivariantProjections_ExistsEquivariantProjOfLeSumIrreducible
import Definitions.hex_16.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FinIso
import Theorems.hex_91.hex_46.Thm_PositivityTheory_Rg_BcB_F_F5_Bo_FiniteIsomorphism_isoV_of_map
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_8c.hex_47.Thm_GlobalTheory_BorelCoh_exists_equivariant_proj_of_irreducible_family
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.F5.Bo PositivityTheory.Rg.BcB.F.F5.Bo.FiniteIsomorphism
open PositivityTheory.Rg.BcB.SpectralAccumulation.AdmDiscPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace PositivityTheory.Rg.BcB.F.F5.Bo.FiniteIsomorphism
theorem _root_.solution {k : ℕ} (V : Fin k → Submodule ℂ (Sm E N)) (hV : ∀ i, IsDiscrete (V i))
    (hn : ∀ i j, i ≠ j → ¬ SpectralAccumulation.IsoV (V i) (V j)) (φ : Fin k → Sm E N) (hφV : ∀ i, φ i ∈ V i)
    (hφ0 : ∀ i, φ i ≠ 0) : LinearIndependent ℂ φ := by
  classical
  rw [linearIndependent_iff']
  intro s g hs i hi
  obtain ⟨p, -, -, hpid, hp0⟩ := GlobalTheory.BorelCoh.exists_equivariant_proj_of_irreducible_family (Sm E N) (Op E N)
    (Fin k) act V (fun i => (hV i).stable) (fun i => (hV i).ne_bot) (fun i W hW hst => (hV i).irred W hW hst)
    (fun i j hij f hf hfV x hx => by
      by_contra hx0
      exact hn i j hij (isoV_of_map (hV i) (hV j) f hf hfV ⟨x, hx, hx0⟩)) i
  have h := congrArg p hs
  rw [map_sum, map_zero, Finset.sum_eq_single i (fun j _ hji => by rw [map_smul, hp0 j hji _ (hφV j), smul_zero])
    (fun h' => absurd hi h'), map_smul, hpid _ (hφV i)] at h
  exact (smul_eq_zero.1 h).resolve_right (hφ0 i)
end PositivityTheory.Rg.BcB.F.F5.Bo.FiniteIsomorphism
