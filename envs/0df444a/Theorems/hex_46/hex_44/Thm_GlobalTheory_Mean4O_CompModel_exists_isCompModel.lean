-- Prove2me | Theorems.hex_46.hex_44.Thm_GlobalTheory_Mean4O_CompModel_exists_isCompModel
-- name    : GlobalTheory.Mean4O.CompModel.exists_isCompModel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:49:05.034482+00:00
-- url     : https://prove2.me/theorems/4644604e-e319-55b2-b133-64f8ed7c909b
-- title:
--   Comp Model: exists is Comp Model
-- statement:
--   The Comp Model construction uses the exists is Comp Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsCompModel.lean#L104-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsCompModel.lean#L104-L123

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Definitions.hex_da.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseChange
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompModel
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CompModel

theorem GlobalTheory.Mean4O.CompModel.exists_isCompModel : ∀ (D : D7) (O : Setup D) (A : SlopeTestRemainingChoices O.Y), O.IsFlagHeightData A → ∀ (c : O.s.Comp) (M : TrueGeo.Model (O.var c)) (hM : IsArithVar M.p (Formalism.MainNotions.WeightThresholdDefs.dimY O.Y)), ∃ b : O.Y.Pt → M.X, (∀ y : ShFam.Pad.Pt O.s, ShFam.Pad.compPt O.s y = c → b y = M.j (baseOn O.Φ c y)) ∧ IsCompModel A c (@ArMod.mk _ (𝓞 D.what₂.LL) _ M.X hM.isIntegral M.p hM) b := by sorry
