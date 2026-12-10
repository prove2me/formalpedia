-- Prove2me | solution 2 for P2M_GlobalTheory_CompanionTheory_Ar_abelian__LamModel_hyps_inhabited_bdb0d40302ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:15:37.354134+00:00
-- url     : https://prove2.me/submissions/ac71448b-ff2e-4a3f-9fec-2fc4ea5468ed

import Mathlib
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a1.hex_cf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NormEmbeddingHostFormConstantEq
import Definitions.hex_08.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AlgebraicLawsModuliSchemeGoodLevel
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_87.hex_ec.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NormSSqFrameOf
import Theorems.hex_4e.hex_5e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_abelian__LamModel_exists_basis_eced7dc0cce5
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ff.hex_05.Thm_GlobalTheory_BoxSpan_exists_basis
import Theorems.hex_51.hex_f0.Thm_GlobalTheory_FamAlg_exists_basis
import Theorems.hex_af.hex_80.Thm_GlobalTheory_GenericFreeness_IsBasisAway_exists_basis
import Theorems.hex_6b.hex_ea.Thm_GlobalTheory_IntegralCombination_exists_basis
import Theorems.hex_f1.hex_db.Thm_GlobalTheory_LocalQuad_FiveVar_exists_basis
import Theorems.hex_d3.hex_20.Thm_GlobalTheory_Member_Inhab_exists_ctx_ok_at_lift
import Theorems.hex_cc.hex_da.Thm_GlobalTheory_OneBasis_Bridge_exists_basis
import Theorems.hex_bf.hex_26.Thm_GlobalTheory_QuadraticZeta_exists_basis
import Theorems.hex_78.hex_ea.Thm_GlobalTheory_SecBasis_exists_basis
import Theorems.hex_58.hex_cc.Thm_GlobalTheory_SectionLimit_exists_basis
import Theorems.hex_4c.hex_fe.Thm_GlobalTheory_TateSeq_exists_basis
import Theorems.hex_f2.hex_55.Thm_GlobalTheory_ThetaReal_UnivBasis_exists_basis
import Theorems.hex_a8.hex_fc.Thm_GlobalTheory_VVRank_exists_basis
import Theorems.hex_3e.hex_9c.Thm_GlobalTheory_ValuesTorsion_exists_basis
import Theorems.hex_b7.hex_1a.Thm_GlobalTheory_ZH_MinorBundle_exists_basis
import Theorems.hex_89.hex_0a.Thm_P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_exists_levelLaws_at_lift_6c38869d389b
import Theorems.hex_29.hex_77.Thm_P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_exists_sizeRows_f873e2fa8c6d
import Theorems.hex_f2.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMeanContinuity_exists_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.abelian₂ GlobalTheory.CompanionTheory.Ar.abelian₂.LamModel
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.NormVectorIdentities.Items Formalism.L2.DIV
open scoped Matrix ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.Ar.abelian₂.LamModel
theorem _root_.solution (D : D7) (hf : 16 ≤ D.R.f) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ D.R.m)
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hd : Dom a n) :
    ∃ (l : Level (hostOfRecord D)) (Xo : Moduli (datumW D j hj) l) (c : Coeff l) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r)
      (dict : ∀ σ : c.F →+* ℂ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r) (S L : ℝ) (N : ℕ),
      LevelLaws U (D.sp.W j) dict ∧ SizeRows D l.M S L ∧
        (absA (datumW D j hj) a : ℝ) + D.R.f * D.R.r * n ≤ S ∧
        Nonempty (Module.Basis (Fin N) c.F (cusp Xo c U a n)) := by
  obtain ⟨l₀, -⟩ := GlobalTheory.Member.Inhab.exists_ctx_ok_at_lift D j hj
  let l : Level (hostOfRecord D) := { l₀ with A := 1, A_pos := one_pos }
  obtain ⟨-, Xo, c, U, dict, h⟩ := LevelModel.exists_levelLaws_at_lift D j hj l rfl
  have h0 : (0 : ℝ) ≤ (absA (datumW D j hj) a : ℝ) + D.R.f * D.R.r * n := by positivity
  obtain ⟨L, hL⟩ := LevelModel.exists_sizeRows D l.M ((absA (datumW D j hj) a : ℝ) + D.R.f * D.R.r * n + 1) hf
    (by linarith)
  obtain ⟨N, hN⟩ := exists_basis h a n hd
  exact ⟨l, Xo, c, U, dict, _, L, N, h, hL, by linarith, hN⟩
end GlobalTheory.CompanionTheory.Ar.abelian₂.LamModel
