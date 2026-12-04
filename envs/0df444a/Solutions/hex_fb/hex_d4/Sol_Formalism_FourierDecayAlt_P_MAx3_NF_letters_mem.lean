-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.letters_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:11:03.142235+00:00
-- url     : https://prove2.me/submissions/9392fba9-a2e1-4a05-af9d-596c11cccbc2

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_ad.hex_95.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_m22C
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_26.hex_1c.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GG
import Theorems.hex_6f.hex_88.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GGi
import Theorems.hex_d5.hex_4e.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_c
import Theorems.hex_77.hex_e7.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cb
import Theorems.hex_b2.hex_07.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cbi
import Theorems.hex_cc.hex_ac.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_ci
import Theorems.hex_98.hex_ca.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__b_202003117e66
import Theorems.hex_a4.hex_0a.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__bi_812628c5ee53
import Theorems.hex_bd.hex_db.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__i_0b1ea39e3534


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution (Z : Subalgebra ℂ A) (hp : ∀ m, L.p m ∈ Z) (hfn : ∀ y ∈ L.fns, y ∈ Z) (hn : L.nab ∈ Z)
    (y : ℂ) : L.Ahat y ∈ Z ∧ L.R0 y ∈ Z ∧ la L y ∈ Z ∧ lb L y ∈ Z := by
  have hT : L.Tprod y ∈ matC Z := Subalgebra.list_prod_mem _ fun x hx => by
    obtain ⟨m, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hx)
    exact m22C Z _ _ _ _ (add_mem (Z.algebraMap_mem _) (hp m)) (neg_mem (hfn _ (m_c L m)))
      (hfn _ (m_ci L m)) Z.zero_mem
  have hA : L.Ar y ∈ Z := hT 0 0
  have hB : L.Br y ∈ Z := hT 1 0
  have prodZ : ∀ f : Fin r → A, (∀ i, f i ∈ Z) → (List.ofFn f).prod ∈ Z := fun f hf =>
    Subalgebra.list_prod_mem _ fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact hf i
  have hDr : L.Dr ∈ Z := prodZ _ fun i => hfn _ (m_c L i)
  have hDri : L.Dri ∈ Z := prodZ _ fun i => hfn _ (m_ci L i)
  have hDrb : L.Drb ∈ Z := prodZ _ fun i => hfn _ (m_cb L i)
  have hDrbi : L.Drbi ∈ Z := prodZ _ fun i => hfn _ (m_cbi L i)
  have hAh : L.Ahat y ∈ Z := mul_mem hDr hA
  have hl0 : L.l0 y ∈ Z := sub_mem (neg_mem hn) (mul_mem (Z.algebraMap_mem _)
    (mul_mem (hfn _ (m_ζb L)) (hfn _ (m_GGi L))))
  have hR : L.R0 y ∈ Z := mul_mem (mul_mem hDrb (hfn _ (m_GG L))) (add_mem (mul_mem hl0 hA) hB)
  refine ⟨hAh, hR, mul_mem (mul_mem (hfn _ (m_ζi L)) hDri) hAh, mul_mem (mul_mem (hfn _ (m_ζbi L)) hDrbi) hR⟩
end Formalism.FourierDecayAlt.P.MAx3.NF
