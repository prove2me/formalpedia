-- Prove2me | Theorems.hex_38.hex_e3.Thm_GlobalTheory_FlagBundle_ProjPts_val_eq_of_adjoin
-- name    : GlobalTheory.FlagBundle.ProjPts.val_eq_of_adjoin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:21:56.775795+00:00
-- url     : https://prove2.me/theorems/38e3941b-9f95-55a8-82cd-d263d1feccd4
-- title:
--   Proj Pts: val eq of adjoin
-- statement:
--   The Proj Pts construction uses the val eq of adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProjectiveBundlePointsOfRationalModel.lean#L63-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProjectiveBundlePointsOfRationalModel.lean#L63-L79

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_0a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjectiveBundlePointsOfRationalModel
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
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.ProjPts
open GlobalTheory.ZH.RatModel GlobalTheory.Points
variable {F Ω Ω' : Type} [Field F] [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
  {M : RatModel F Ω} {M' : RatModel F Ω'} {φ : Ω →ₐ[F] Ω'} {f : M'.Z ⟶ M.Z}
variable {K : Type} [Field K]

theorem GlobalTheory.FlagBundle.ProjPts.val_eq_of_adjoin {U : M.Z.Opens} {p q : Sp K ⟶ M.Z}
    (hp : p (IsLocalRing.closedPoint K) ∈ U) (hq : q (IsLocalRing.closedPoint K) ∈ U) {T : Set Ω}
    (hT : M.ringOn U = Algebra.adjoin F T) (h0 : ∀ a, M.val p (algebraMap F Ω a) = M.val q (algebraMap F Ω a))
    (h1 : ∀ a ∈ T, M.val p a = M.val q a) : ∀ a ∈ M.ringOn U, M.val p a = M.val q a := by sorry
