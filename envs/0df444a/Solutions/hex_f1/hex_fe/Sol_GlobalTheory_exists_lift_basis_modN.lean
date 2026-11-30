-- Prove2me | solution 1 for GlobalTheory.exists_lift_basis_modN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:26:08.041144+00:00
-- url     : https://prove2.me/submissions/d241d4b3-cadb-43bc-96bc-47d9478e3f31

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisModN
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftBasisModN
import Theorems.hex_53.hex_fd.Thm_GlobalTheory_ModNBasis_exists_basis_modN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H)
    (N : ℕ), 0 < N → ∃ e : Fin (D.p + D.q) → D.La,
      (∀ a : D.La, ∃ c : Fin (D.p + D.q) → 𝓞 E, D.ModN N (a - ∑ i, c i • e i)) ∧
      ∀ c : Fin (D.p + D.q) → 𝓞 E, D.ModN N (∑ i, c i • e i) → ∀ i, ∃ b : 𝓞 E, c i = N • b := by
  intro E _ _ _ H D N hN
  haveI := D.fin
  haveI := D.proj
  have hN0 : (N : 𝓞 E) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨e, h1, h2⟩ := GlobalTheory.ModNBasis.exists_basis_modN (M := D.La) hN0
  rw [← D.rank]
  refine ⟨e, fun a => ?_, fun c hc i => ?_⟩
  · obtain ⟨c, w, hw⟩ := h1 a
    exact ⟨c, w, by rw [hw, Nat.cast_smul_eq_nsmul]⟩
  · obtain ⟨w, hw⟩ := hc
    obtain ⟨b, hb⟩ := h2 c ⟨w, by rw [hw, Nat.cast_smul_eq_nsmul]⟩ i
    exact ⟨b, by rw [hb, nsmul_eq_mul]⟩
end GlobalTheory
