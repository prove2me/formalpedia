-- Prove2me | Theorems.hex_0d.hex_a7.Thm_GlobalTheory_MixedGlobalChern_chDiv_eq_chern
-- name    : GlobalTheory.MixedGlobalChern.chDiv_eq_chern
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:08:54.17816+00:00
-- url     : https://prove2.me/theorems/0da708d3-7364-51bb-9f0e-5581e999bade
-- title:
--   Mixed Global Chern: ch Div eq chern
-- statement:
--   The Mixed Global Chern construction uses the ch Div eq chern property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalAtOfLocalRoots.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalAtOfLocalRoots.lean#L34-L44

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
import Definitions.hex_e2.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalAtOfLocalRoots
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_HodgeTateGlobal_chDiv_eq_chern
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open Finset GlobalTheory.HodgeTateGlobal
open GlobalTheory GlobalTheory.MixedGlobalChern
variable {D : D7} {p : ℕ} [Fact p.Prime] {N j : ℕ} {jc : KW p →+* ℂ}

theorem GlobalTheory.MixedGlobalChern.chDiv_eq_chern {rk : Emb D p → ℕ} {chern : MvPolynomial (Rt D.what₂.Tau N) ℝ →ₗ[ℝ] ℝ} (M : DV.Mdl D p N rk)
    (rt : Bool × Rt D.what₂.Tau N → M.Z.LB) (h5 : Cons M rt chern) {r : ℕ} (x : Fin r → M.Z.LB) {k m : ℕ}
    (hm : k + m = dimFl D.what₂.Tau N) {H G : MvPolynomial (Vm D.what₂.Tau N) ℚ}
    (hH : H.IsWeightedHomogeneous (wt D.what₂.Tau N) k) (hG : G.IsWeightedHomogeneous (wt D.what₂.Tau N) m)
    (h : ∀ Q, M.Z.capDeg M.Z.divP ((∑ l, M.Z.c1 (x l) ^ k) * Q) = M.Z.capDeg M.Z.divP (evC M rt H * Q)) :
    chDiv x k (evC M rt G) / (M.cov : ℝ) =
      chern (C ((Nat.factorial k : ℝ)⁻¹) * collapse D _ (toR H) * collapse D _ (toR G)) := by sorry
