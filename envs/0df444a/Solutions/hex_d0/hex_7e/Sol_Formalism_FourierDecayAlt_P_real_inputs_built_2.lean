-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.real_inputs_built
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:32:53.274495+00:00
-- url     : https://prove2.me/submissions/c8bed981-31b4-4146-a352-d79b7475966e

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_61.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroEstimateProduct
import Definitions.hex_23.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConcreteBoundOfRecursion
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_62.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondPolynomialClauses
import Definitions.hex_0a.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockEstimatesSumForm
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Theorems.hex_00.hex_de.Thm_Formalism_FourierDecayAlt_P_jct_parts
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_61.hex_ce.Thm_Formalism_FourierDecayAlt_P_cutoff_smooth
import Theorems.hex_5d.hex_13.Thm_Formalism_FourierDecayAlt_P_good_of_admissible
import Theorems.hex_c6.hex_6e.Thm_Formalism_FourierDecayAlt_P_lemma_E_of_model
import Theorems.hex_94.hex_1d.Thm_Formalism_FourierDecayAlt_P_lemma_E_of_residue
import Theorems.hex_11.hex_ac.Thm_Formalism_FourierDecayAlt_P_level_zero_holds
import Theorems.hex_f3.hex_f5.Thm_Formalism_FourierDecayAlt_P_real_inputs_concrete_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField MeasureTheory Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
noncomputable section
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : JCT.RealInputsBuilt := by
  intro hPA hRMF hPD hFS hMA hIB hMu hLEM
  obtain ⟨C₆, hC₆, hLE⟩ := lemma_E_of_model lemma_E_of_residue level_zero_holds good_of_admissible hLEM
  refine ⟨C₆, hC₆, ?_⟩
  intro C₄ E _ _ _ Wp Wq _ _ _ _ _ _ S T f χ ν' m₀ top A₀ L j lam c Cm σ Lw Ll Ll' H _ _ Vt hg1 hg2 hU hB hIn
    Kr hK0 Th e
  obtain ⟨hPos, hGr, hInt, hP1, hP23, hT, hPG⟩ :=
    jct_parts hPA hRMF hPD hFS hMA hIB hMu C₄ C₆ E Wp Wq S T f χ ν' m₀ top A₀ L j lam c Cm σ Lw Ll Ll' H Vt
      hg1 hg2 hU hB hIn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsm, hcut, hmod, -⟩ := hIn
  have hE : C.LemmaE S (JCT.jvModel S j Cm) :=
    hLE E Wp Wq S T f χ ν' m₀ top A₀ L j lam c Cm σ hB
      (fun v ε hε => cutoff_smooth _ _ _ _ (T v).base χ (f v) ε hB.1 (hsm v) hε) hcut hmod
  exact real_inputs_concrete_holds E Wp Wq S (JCT.jvModel S j Cm) H Vt C₄ hg1 hg2 hPos hGr hInt hP1 hP23 hT hE
    hPG Kr hK0 Th e
end Formalism.FourierDecayAlt.P
