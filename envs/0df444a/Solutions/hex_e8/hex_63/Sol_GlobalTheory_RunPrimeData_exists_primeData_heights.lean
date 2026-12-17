-- Prove2me | solution 1 for GlobalTheory.RunPrimeData.exists_primeData_heights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:39:35.365456+00:00
-- url     : https://prove2.me/submissions/49dae445-d395-4d7f-b077-907547312e5a

import Mathlib
import Definitions.hex_8a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AuxiliaryCuspFormConstantMonotone
import Definitions.hex_fe.hex_26.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeightInequalitiesIndefiniteLiftIndexStatement
import Definitions.hex_da.hex_94.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeightInequalityDefiniteLiftIndexStatement
import Definitions.hex_4d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRealisationPrimeDataCurveLiftingStatement
import Definitions.hex_20.hex_de.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPrimeDataCurveLiftingHeightBounds
import Theorems.hex_c0.hex_08.Thm_GlobalTheory_NoCommonZeroCompare_IsQuad_cc
import Theorems.hex_21.hex_19.Thm_GlobalTheory_RunPrimeData_exists_primeData_heights_of
import Theorems.hex_22.hex_11.Thm_GlobalTheory_T_exists_realisationPrimeData_curve_lifting
import Theorems.hex_4c.hex_f8.Thm_GlobalTheory_T_heightInequalities_indefinite_liftIndex
import Theorems.hex_37.hex_d6.Thm_GlobalTheory_T_heightInequality_definite_liftIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
open GlobalTheory GlobalTheory.RunPrimeData
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.RunPrimeData
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (large₂ : SizeData₂ D) (H : KHyp) (C2 A2 CT : ℝ) (ka wL wF : WeightFamilies.Wt D j) (Tn nP nW : ℕ) (h0 : ℝ) (S : Scal (recB h.toLawsCore)) (nus : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO) → ℝ) (CL : ℝ), FnAlgClosed (T.Q.Xo j) T.Q.c → PageOK large₂ (recPJ h j hj) H C2 A2 CT ka wL wF Tn nP nW h0 → HypC large₂ (recPJ h j hj) H C2 A2 7 0 CT S ka wL wF Tn nP nW h0 nus → 0 < CL → (∀ w : WeightFamilies.Wt D j, LAMwAt large₂ (recB h.toLawsCore) j w CL 2) → ∀ G : GlobalFamilyData (recPJ h j hj) ka wL wF, GenOK h j hj large₂ G S (cc D large₂ C2 A2 7 wL) → (j < D.R.m → EtaOK h j hj large₂ wL G.iet G.et) → G.TiedTh S (gcR large₂ (recB h.toLawsCore)) → (∀ la, InBasis G la) → Real.log G.del ≤ 1041 * Zb D large₂ ^ 3 → CombBound G S (cc D large₂ C2 A2 7 wL) nus → ∃ Qf : ∀ la, LocalPointData (gd2Xplus G (extAll h j hj) (intAtExt_extAll h j hj)) la, (∀ la, (Qf la).InCurve) ∧ (∀ la, (Qf la).InTie S) ∧ (∀ la, (Qf la).InLiftC S (gcR large₂ (recB h.toLawsCore)) (prwR large₂) Tn) ∧ Heights Qf (gcR large₂ (recB h.toLawsCore)) (phR large₂ (recB h.toLawsCore) CL wL) (prwR large₂) (WeightFamilies.PPv D large₂ 200000 2) :=
  exists_primeData_heights_of GlobalTheory.T.heightInequalities_indefinite_liftIndex GlobalTheory.T.heightInequality_definite_liftIndex GlobalTheory.T.exists_realisationPrimeData_curve_lifting
end GlobalTheory.RunPrimeData
