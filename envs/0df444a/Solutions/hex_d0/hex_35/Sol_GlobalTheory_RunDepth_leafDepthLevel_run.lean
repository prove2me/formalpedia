-- Prove2me | solution 1 for GlobalTheory.RunDepth.leafDepthLevel_run
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:35:58.415636+00:00
-- url     : https://prove2.me/submissions/32e2a55b-5c25-437d-80d6-99ff5ef017e9

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_07.hex_50.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRowsStatement
import Definitions.hex_e0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBoundStatement
import Definitions.hex_7f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthParamsPlusMinusCountsEqKappaStatement
import Definitions.hex_a9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RunDepthDataLawsAndFiniteLocalDepthStatement
import Definitions.hex_25.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RamificationIndexGeOfResCharDvdLevelStatement
import Definitions.hex_e8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegreeStatement
import Definitions.hex_58.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeafDepthLevelRun
import Theorems.hex_05.hex_44.Thm_Formalism_EigenvalueLevelCeiling_plc_conjPl
import Theorems.hex_3a.hex_08.Thm_Formalism_L2_Indef_Tree_DepthTie_leafDepthLevel_core
import Theorems.hex_e4.hex_62.Thm_Formalism_L2_Indef_Tree_DepthTie_resChar_below
import Theorems.hex_22.hex_4c.Thm_Formalism_L2_Pj_level_M
import Theorems.hex_ae.hex_ab.Thm_GlobalTheory_T_degree_weightKappa_le_pageBound
import Theorems.hex_5e.hex_4b.Thm_GlobalTheory_T_depthParams_plusMinusCounts_eq_kappa
import Theorems.hex_e8.hex_dd.Thm_GlobalTheory_T_mul_rows_scaledWeight_le_kappaRows
import Theorems.hex_a4.hex_b6.Thm_GlobalTheory_T_ramificationIndex_ge_of_resChar_dvd_level
import Theorems.hex_33.hex_14.Thm_GlobalTheory_T_runDepthData_laws_and_finite_local_depth
import Theorems.hex_fb.hex_1d.Thm_GlobalTheory_T_weightExponents_embeddings_degree
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth
open GlobalTheory GlobalTheory.RunDepth
theorem solution : ∀ (D : D7) (L : SizeData₂ D) (Pm : ParameterChoice' D L) (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (T : Core D) (EX : ErrX D) [StarRing (𝓞 D.host.E)] (K : Type) [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 T.Q.c.F) (𝓞 K)] [Algebra.IsIntegral (𝓞 T.Q.c.F) (𝓞 K)] [Algebra (𝓞 D.host.E) K] (Bs : DefBase K) (Df : DefSide Bs) (S : IndefData Df) (P : Type) [Group P] [Finite P] (oc : OnConst) (O : OnObj S P oc) (ι : Bs.J → ℕ) (N : IndefNum Bs), LawsM T → RunTie T EX Tp hK O ι → LeafPage O → LeafSizes O → 3 ≤ L.sc.x → (D.R.k : ℝ) * L.sc.b' ≤ L.sc.b → ContentEqualsDatumContent N (numOf D L) ι → LeafDepthLevel N O := by
  intro D L Pm Tp hK T EX _ K _ _ _ _ _ _ Bs Df S P _ _ oc O ι N hM hR hPg _ hx hb tF
  have hL := (GlobalTheory.T.runDepthData_laws_and_finite_local_depth D L Pm Tp hK T EX hM hR.star_eq).1
  refine DepthTie.leafDepthLevel_core T (depOf T EX Tp hK) O ι N (numOf D L) hL hR.E_eq hR.σ_eq hR.nn_eq hR.T_eq
    ⟨hR.jets_eq_fact, hR.g2_eq, hR.cmQuadraticForm_eq_alternatingForm, hR.dd_eq, hR.sm_eq⟩ hR.conj (fun j => GlobalTheory.T.depthParams_plusMinusCounts_eq_kappa D L Pm Tp hK (ι j) (hR.inR j)) hPg tF
    ⟨hR.jets_eq_fact, hR.g2_eq, hR.cmQuadraticForm_eq_alternatingForm, hR.dd_eq, hR.sm_eq⟩ (fun j => (WeightAlgebra.DF (kaR Tp hK (ι j)) : ℝ)) ?_ ?_ ?_
  · intro j
    have h1 : DF (T.Q.Dw (ι j)) ((depOf T EX Tp hK).aL (ι j)) = WeightAlgebra.DF (lR Tp hK (ι j)) :=
      (GlobalTheory.T.weightExponents_embeddings_degree D T.Q hM.pins (ι j) (hR.inR j) (lR Tp hK (ι j))).1
    have h2 := (GlobalTheory.T.mul_rows_scaledWeight_le_kappaRows D L Pm Tp hK (ι j) (plOf D (false, 0))).2.2
    simp only [h1, hR.T_eq]
    exact_mod_cast h2
  · intro j
    have h := (GlobalTheory.T.degree_weightKappa_le_pageBound D L Pm Tp hK hx hb (ι j) (hR.inR j)).2
    rw [hR.jets_eq_fact, hR.g2_eq]
    exact ⟨h 0, h 1⟩
  · intro w _ hw
    have key : ∀ v : HeightOneSpectrum (𝓞 K), plc v = plc w → (plc w : ℝ) - 1 ≤ DepthTie.e2 T.Q.c v := by
      intro v hv
      have hc : resCharOf (placeBelow (K := T.Q.c.F) v) = plc w := (DepthTie.resChar_below v).trans hv
      have hd : resCharOf (placeBelow (K := T.Q.c.F) v) ∣ T.Q.l.M := by
        rw [hc, level_M T hM]
        rcases hw with h | h
        · rw [h, hR.jets_eq_fact]; exact Dvd.intro _ rfl
        · rw [h, hR.g2_eq]; exact Dvd.intro_left _ rfl
      have h := GlobalTheory.T.ramificationIndex_ge_of_resChar_dvd_level _ _ T.Q.l T.Q.c _ hd
      rw [hc] at h
      have h' : plc w ≤ DepthTie.e2 T.Q.c v + 1 := by unfold DepthTie.e2; omega
      have h'' : (plc w : ℝ) ≤ (DepthTie.e2 T.Q.c v : ℝ) + 1 := by exact_mod_cast h'
      linarith
    exact ⟨key w rfl, key _ (plc_conjPl w)⟩
