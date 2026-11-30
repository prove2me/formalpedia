-- Prove2me | solution 1 for PositivityTheory.Xgp.W.exists_penFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:52:14.974273+00:00
-- url     : https://prove2.me/submissions/ea35bac3-784c-4d2f-be53-8946a738a2bb

import Mathlib
import Definitions.hex_0e.hex_50.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapSumMinor
import Definitions.hex_d4.hex_42.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPenFrame
import Theorems.hex_bf.hex_95.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_relevant_99031b883ef8
import Theorems.hex_44.hex_62.Thm_PositivityTheory_Xgp_W_IsPt_le
import Theorems.hex_c2.hex_20.Thm_PositivityTheory_Xgp_W_core
import Theorems.hex_34.hex_c6.Thm_PositivityTheory_Xgp_W_exists_hasVal_of_regAt
import Theorems.hex_a3.hex_2d.Thm_PositivityTheory_Xgp_W_isPt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)
namespace PositivityTheory.Xgp.W
theorem _root_.solution {τ : Ψ} {a b ca cb : Fin N} {k₀ : K} (hb : (b : ℕ) = a + 1)
    (hab : (b : ℕ) < j ∨ j ≤ (a : ℕ)) (hk : M.blk (τ, a) = some k₀) (hca : (ca : ℕ) = lastCol N j a)
    (hcb : (cb : ℕ) = ca + 1) {z : (Σ k, ι k) → L} (hz : IsPt y z) (c : ∀ k, ι k) (hc : ∀ k, z ⟨k, c k⟩ ≠ 0) :
    Nonempty (PenFrame y k₀ (vecB M τ a k₀ ca cb) (cFac M τ a) (eDeg M τ a k₀) z c) := by
  obtain ⟨cb', hcb'⟩ := Classical.axiomOfChoice (isPt_base M hz).1
  obtain ⟨F, hF, hG⟩ := M.frames _ (RingHom.ker_isPrime _) (CoordinateConeArithVar.relevant _ cb' hcb')
    (isPt_base M hz).le
  have hG' : M.GoodAt F (mCoordIdeal (basePart M.blk z)) := hG
  choose uv huv using fun q I => exists_hasVal_of_regAt (hG'.2.1 q I).1
  have hυ : ∀ i, ∃ v, M.blk (τ, i) = none → HasVal M.x (basePart M.blk z) (F.υ (τ, i)) v := fun i => by
    by_cases h : M.blk (τ, i) = none
    · exact (exists_hasVal_of_regAt (hG'.2.2 _ h).2.1).imp fun _ hv _ => hv
    · exact ⟨0, fun h' => absurd h' h⟩
  choose υv hυ using hυ
  obtain ⟨PF, -⟩ := core M ⟨M.j_le, hb, hab, hca, hcb⟩ hk hz c hc hF hG' uv huv υv hυ
  exact ⟨PF⟩
end PositivityTheory.Xgp.W
