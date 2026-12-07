-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_abelian__LamModel_lamConst_pos_2b1dfdf7309b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:20:52.964903+00:00
-- url     : https://prove2.me/submissions/1cb993f2-aa1b-46f2-a16e-747bcd432aba

import Mathlib
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a1.hex_cf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NormEmbeddingHostFormConstantEq
import Definitions.hex_08.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AlgebraicLawsModuliSchemeGoodLevel
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_87.hex_ec.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NormSSqFrameOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
theorem _root_.solution {D : D7} {M : ℕ} {S L C Om : ℝ} (hC : 0 < C) (h : SizeRows D M S L) :
    0 < lamConst C D.R.f D.R.r L (dE D.host.E) Om S := by
  obtain ⟨hf, hL, hS, -⟩ := h
  have hf' : (0 : ℝ) < D.R.f := by exact_mod_cast lt_of_lt_of_le (by norm_num) hf
  have hr : (0 : ℝ) < D.R.r := by
    have := D.R.m_add_three_le_k
    exact_mod_cast (show 0 < D.R.r by unfold Ranks.r; omega)
  have h1 := Real.log_nonneg hS
  have hL' : 0 < L := by linarith
  have hS' : 0 < S := by linarith
  unfold lamConst
  positivity
end GlobalTheory.CompanionTheory.Ar.abelian₂.LamModel
