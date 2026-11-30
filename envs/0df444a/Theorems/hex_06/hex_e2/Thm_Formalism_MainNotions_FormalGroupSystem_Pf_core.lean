-- Prove2me | Theorems.hex_06.hex_e2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_core
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:54:55.026427+00:00
-- url     : https://prove2.me/theorems/06e29264-4aa1-4546-b5db-90270327bebe
-- title:
--   Pf: core
-- statement:
--   The Pf construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean#L131-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean#L131-L203

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.core (D : Formalism.BasicNotions.D7) (G : GAtP p) (v0 : Fin G.P.nV) (e : ℕ)
    (hs1 : G.Mna.map (((p : G.O) ^ e) • LinearMap.id) ≤ G.M) (hs2 : G.M ≤ G.Mna)
    (h9 : Formalism.MainNotions.SelectionLemmas.Conclusion1 D G) (h12a : ∀ v, ∀ F ∈ G.Mna, G.yv v F ∈ G.Mna)
    (h12b : ∀ v, ∀ F ∈ G.M, G.yv v F ∈ G.M) (h13 : G.FinClasses)
    (VV : Finset (Fin G.P.nV)) (t Sv : Fin G.P.nV → ℕ) (Dd cStar S m : ℕ) (κ : Fin G.P.nV → ℝ)
    (V' : Submodule G.O G.Fn) (hm : 1 ≤ m) (hS : ∀ v ∈ VV, Sv v ≤ S)
    (hLP : ∀ v ∈ VV, LPprime (W := G.P.W v) (Qq := G.P.Qq v) (O := G.O) (Kf := G.Kf) p (G.P.n' v) (G.P.ι v)
      (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) (t v) Dd (κ v) cStar)
    (hsat : Formalism.MainNotions.SelectionLemmas.IsSaturatedIn (G.M ⊓ V') G.M) (hSig : (m : ℝ) * ∑ v ∈ VV, κ v ≤ 1 / 2) :
    prodIdeal G VV m Sv G.M ⊓ (Ideal.span {(p : G.O) ^ (e + tau VV m Dd t)}) • G.M ⊓ V' ≤
        (Ideal.span {(p : G.O) ^ (e + tau VV m Dd t)}) • (G.M ⊓ V') ∧
    ∃ ℓ : ℕ, Module.length G.O (↥(G.M ⊓ V') ⧸ Submodule.comap (G.M ⊓ V').subtype
        (prodIdeal G VV m Sv G.M ⊓ (Ideal.span {(p : G.O) ^ (e + tau VV m Dd t)}) • G.M ⊓ V')) = ℓ ∧
      (ℓ : ℝ) ≤ ((Module.length G.O (G.O ⧸ Ideal.span {(p : G.O)})).toNat : ℝ) *
        ((G.d : ℝ) * (((e + tau VV m Dd t : ℕ) : ℝ) + 2 * S * ((m : ℝ) * ∑ v ∈ VV, κ v))) := by sorry
