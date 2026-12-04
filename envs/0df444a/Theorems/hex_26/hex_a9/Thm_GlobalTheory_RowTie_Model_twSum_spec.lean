-- Prove2me | Theorems.hex_26.hex_a9.Thm_GlobalTheory_RowTie_Model_twSum_spec
-- name    : GlobalTheory.RowTie.Model.twSum_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:14.157729+00:00
-- url     : https://prove2.me/theorems/26a94961-70bf-573d-9a4a-103a8a1951de
-- title:
--   Model: tw Sum spec
-- statement:
--   The Model construction uses the tw Sum spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotIsobaricRigid.lean#L351-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotIsobaricRigid.lean#L351-L364

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowTie GlobalTheory.RowTie.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable (N : NData R H what₂) [IsEmpty N.Loc] (A₀ : NAut N)
    (τ : ∀ k, Fb (H.g k) (H.g_prime k) →* ℂ) (γ : Fin 2 → PlE H → G H.E N.Om)

theorem GlobalTheory.RowTie.Model.twSum_spec (w : PlE H) (L : List ((Σ a : ℕ, (wdAut N A₀ τ γ).CG a) × ℝ)) :
    WD.unr (twSum N (wdAut N A₀ τ γ) L w) ∧
      WD.frobEig (twSum N (wdAut N A₀ τ γ) L w) = ((L.map (ev w) : List ℂ) : Multiset ℂ) := by sorry
