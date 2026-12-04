-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DisoHm.dividedPowerFiltration_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:50:23.380823+00:00
-- url     : https://prove2.me/submissions/8d89151b-7c2b-43ec-89ed-d4578c7b1328

import Mathlib
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_aa.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLiftTensorCompatStatement
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso GlobalTheory.CompanionTheory.DisoHm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DisoHm
namespace GlobalTheory.CompanionTheory.DisoHm
theorem _root_.solution {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) (hJ : J = ⊥) {r : ℕ} (hr : 1 ≤ r) :
    pdP δ r = ⊥ := by
  refine le_bot_iff.1 (Ideal.span_le.2 ?_)
  rintro _ ⟨L, hL, hr', rfl⟩
  have : ∃ q ∈ L, q.1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    have h0 : (L.map Prod.fst).sum = 0 := List.sum_eq_zero (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact hc q hq)
    omega
  obtain ⟨q, hq, hq0⟩ := this
  have hz : δ.dpow q.1 q.2 = 0 := by
    have h2 : q.2 = 0 := by
      have := hL q hq
      rw [hJ] at this
      exact this
    rw [h2]
    exact δ.dpow_eval_zero hq0
  have : (L.map fun q => δ.dpow q.1 q.2).prod = 0 := List.prod_eq_zero (List.mem_map.2 ⟨q, hq, hz⟩)
  rw [this]
  exact zero_mem _
end GlobalTheory.CompanionTheory.DisoHm
