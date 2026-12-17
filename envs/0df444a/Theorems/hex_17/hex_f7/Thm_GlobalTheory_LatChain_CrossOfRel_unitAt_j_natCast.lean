-- Prove2me | Theorems.hex_17.hex_f7.Thm_GlobalTheory_LatChain_CrossOfRel_unitAt_j_natCast
-- name    : GlobalTheory.LatChain.CrossOfRel.unitAt_j_natCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:56:53.042166+00:00
-- url     : https://prove2.me/theorems/17f77d0a-350c-5020-be5f-9f8430931847
-- title:
--   Cross Of Rel: unit At j nat Cast
-- statement:
--   The Cross Of Rel construction uses the unit At j nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverIntegralMatrixConjugation.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverIntegralMatrixConjugation.lean#L20-L24

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_dc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesModPGenericOpen
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_52.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMapGenericPointSpecializes
import Definitions.hex_e8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverIntegralMatrixConjugation
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatChain GlobalTheory.LatChain.CrossOfRel
open GlobalTheory.FrameGlue.ModPTest
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.LatChain.CrossOfRel.unitAt_j_natCast (V : Cover Y) (z : V.G) {m : ℕ} (hm : m ≠ 0) : UnitAt (V.j z) (m : V.X.functionField) := by sorry
