-- Prove2me | solution 1 for GlobalTheory.IwFinFlag.iwasawa_minPar_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:42:15.753518+00:00
-- url     : https://prove2.me/submissions/484407b4-b89a-4333-bba5-8ca6fec6d3d2

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalDecompositionNonsplitPlaceStatement
import Definitions.hex_63.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalDecompositionSplitPlaceStatement
import Definitions.hex_28.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalIwasawaBlockTriangularStatement
import Definitions.hex_ab.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralLeviElementExistsStatement
import Definitions.hex_ba.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicMatrixCoordinatesTriangularStatement
import Definitions.hex_46.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalIwasawaDecomposition
import Theorems.hex_73.hex_cf.Thm_GlobalTheory_IwFinFlag_matrix_map_ringHom_add_smul_sandwich
import Theorems.hex_f5.hex_86.Thm_GlobalTheory_IwFinFlag_mat_mul
import Theorems.hex_b5.hex_32.Thm_GlobalTheory_IwFinFlag_mat_one
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_02.hex_f2.Thm_GlobalTheory_T_integral_levi_element_exists
import Theorems.hex_c8.hex_4e.Thm_GlobalTheory_T_local_decomposition_nonsplit_place
import Theorems.hex_e8.hex_25.Thm_GlobalTheory_T_local_decomposition_split_place
import Theorems.hex_fb.hex_23.Thm_GlobalTheory_T_local_iwasawa_block_triangular
import Theorems.hex_34.hex_5d.Thm_GlobalTheory_T_parabolic_matrix_coordinates_triangular
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open GlobalTheory GlobalTheory.IwFinFlag
set_option maxHeartbeats 1000000
namespace GlobalTheory.IwFinFlag
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (Φ : WittFrame V) (L : _) (a : _), Φ.IsGood D.sp.cm L a → ∀ v (g : GLoc D.sp.cm.sig V.gram v), ∃ p ∈ PLoc Φ.flag0 v, ∃ k ∈ stabLoc D.sp.cm.sig V.gram L v, g = p * k := by
  intro D V Φ L a hG v g
  rcases (em (Formalism.MainNotions.SchurIrreducible.IsSplit (E := D.host.E) v)).elim (GlobalTheory.T.local_decomposition_split_place D V Φ L a hG v · g)
    (GlobalTheory.T.local_decomposition_nonsplit_place D V Φ L a hG v · g) with ⟨q, k, hk, rfl, β, hβ⟩
  obtain ⟨b, α, hb, hα, hα', rfl⟩ := GlobalTheory.T.local_iwasawa_block_triangular D v (wittIndex V) β
  obtain ⟨m, hm, hmα⟩ := GlobalTheory.T.integral_levi_element_exists D V Φ L a hG v α hα hα'
  have hg : q * k = (q * m⁻¹) * (m * k) := by rw [mul_assoc, inv_mul_cancel_left]
  have e1 : (HA.mat (F := D.host.F) (Fv D.host.F v) D.sp.cm.sig V.gram (m⁻¹ * m)).1 = 1 := by rw [inv_mul_cancel]; exact mat_one _ _ _
  exact ⟨q * m⁻¹, GlobalTheory.T.parabolic_matrix_coordinates_triangular D V Φ v (q * m⁻¹) b.1 hb (matrix_map_ringHom_add_smul_sandwich _ _ _ _ _ _ b.1 α.1 (α⁻¹).1 (mat_mul _ _ _ _ _) hβ
    (Units.val_mul b α) hmα _ (mat_mul _ _ _ _ _) e1 α.mul_inv), m * k, mul_mem hm hk, hg⟩
end GlobalTheory.IwFinFlag
