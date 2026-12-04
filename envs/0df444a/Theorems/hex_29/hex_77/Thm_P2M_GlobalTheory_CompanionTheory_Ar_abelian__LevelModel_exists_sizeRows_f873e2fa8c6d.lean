-- Prove2me | Theorems.hex_29.hex_77.Thm_P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_exists_sizeRows_f873e2fa8c6d
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_exists_sizeRows_f873e2fa8c6d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:53:24.015533+00:00
-- url     : https://prove2.me/theorems/2977c971-26a6-5bf4-a5eb-5c9f0a2f2326
-- title:
--   P2 M Global Theory Companion Theory Ar abelian  Level Model exists size Rows f873e2fa8c6d: P2 M Global Theory Companion Theory Ar abelian  Level Model exists size Rows f873e2fa8c6d
-- statement:
--   The P2 M Global Theory Companion Theory Ar abelian  Level Model exists size Rows f873e2fa8c6d construction uses the P2 M Global Theory Companion Theory Ar abelian  Level Model exists size Rows f873e2fa8c6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NormEmbeddingHostFormConstantEq.lean#L140-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NormEmbeddingHostFormConstantEq.lean#L140-L157

import Mathlib
import Definitions.hex_98.hex_f4.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AbsAZero
import Definitions.hex_3d.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_ExistsCtxOkOfPins
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_90.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniformisationDictionaryCharacterLaws
import Definitions.hex_3c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMemberDictionaryContextGoodEmbedding
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NonemptyFrPtComplex
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_a1.hex_cf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NormEmbeddingHostFormConstantEq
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.abelian₂ GlobalTheory.CompanionTheory.Ar.abelian₂.LevelModel
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.Member Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l}

theorem P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_exists_sizeRows_f873e2fa8c6d (D : D7) (M : ℕ) (S : ℝ) (hf : 16 ≤ D.R.f) (hS : 1 ≤ S) : ∃ L : ℝ, SizeRows D M S L := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«abelian₂».«LevelModel».«exists_sizeRows» := P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_exists_sizeRows_f873e2fa8c6d
