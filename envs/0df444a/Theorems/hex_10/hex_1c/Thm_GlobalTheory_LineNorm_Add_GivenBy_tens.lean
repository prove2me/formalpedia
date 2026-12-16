-- Prove2me | Theorems.hex_10.hex_1c.Thm_GlobalTheory_LineNorm_Add_GivenBy_tens
-- name    : GlobalTheory.LineNorm.Add.GivenBy.tens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:57:46.662239+00:00
-- url     : https://prove2.me/theorems/101cd93c-1fed-5510-af01-35945db566ba
-- title:
--   Given By: tens
-- statement:
--   The Given By construction uses the tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FromModelAdd.lean#L96-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FromModelAdd.lean#L96-L112

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_70.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPow
import Definitions.hex_53.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelAdd
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens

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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.LineNorm
open GlobalTheory GlobalTheory.LineNorm GlobalTheory.LineNorm.Add
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {Δ Δ' : Y.Dv} {t t' : Y.X → Y.Fnˣ} {φ φ' : PtFn Y}

theorem GlobalTheory.LineNorm.Add.GivenBy.tens {M : GlobalTheory.TrueGeo.Model Y} {L L' : LB M.X} {m : ℕ} (ht : ∀ y, Δ.IsEqn y (t y))
    (ht' : ∀ y, Δ'.IsEqn y (t' y)) (h : GivenBy Δ t φ M L m) (h' : GivenBy Δ' t' φ' M L' m) :
    GivenBy (Δ + Δ') (fun y => t y * t' y) (fun v e y => φ v e y + φ' v e y) M (CechPic.tens L L') m := by sorry
