-- Prove2me | Theorems.hex_2a.hex_4f.Thm_P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_finVol_of_levelLaws_274277e2c2c5
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_finVol_of_levelLaws_274277e2c2c5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:21:09.835731+00:00
-- url     : https://prove2.me/theorems/2a4f52ca-4398-5a52-9db3-016db3f518cd
-- title:
--   P2 M Global Theory Companion Theory Ar abelian  Level Model fin Vol of level Laws 274277e2c2c5: P2 M Global Theory Companion Theory Ar abelian  Level Model fin Vol of level Laws 274277e2c2c5
-- statement:
--   The P2 M Global Theory Companion Theory Ar abelian  Level Model fin Vol of level Laws 274277e2c2c5 construction uses the P2 M Global Theory Companion Theory Ar abelian  Level Model fin Vol of level Laws 274277e2c2c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NormEmbeddingHostFormConstantEq.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NormEmbeddingHostFormConstantEq.lean#L100-L102

import Mathlib
import Definitions.hex_98.hex_f4.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AbsAZero
import Definitions.hex_3d.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_ExistsCtxOkOfPins
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_90.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniformisationDictionaryCharacterLaws
import Definitions.hex_3c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMemberDictionaryContextGoodEmbedding
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NonemptyFrPtComplex
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_a1.hex_cf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NormEmbeddingHostFormConstantEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.abelian₂ GlobalTheory.CompanionTheory.Ar.abelian₂.LevelModel
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.Member Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l}

theorem P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_finVol_of_levelLaws_274277e2c2c5 {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r} {V : HSp D}
    {dict : ∀ σ : c.F →+* ℂ, GA D V → Σ k, Frame ((U σ).X k).Ψ D.R.r} (h : LevelLaws U V dict) : FinVol V := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«abelian₂».«LevelModel».«finVol_of_levelLaws» := P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_finVol_of_levelLaws_274277e2c2c5
