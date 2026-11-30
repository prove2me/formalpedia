-- Prove2me | solution 1 for Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.column_assembly_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:29:37.899467+00:00
-- url     : https://prove2.me/submissions/2b127361-6e4c-4cc2-afc3-9b0cf666f2ba

import Definitions.hex_c5.hex_bb.Def_Formalism_TruncatedSeriesCounting_RamifiedValuationInequality
import Definitions.hex_95.hex_3e.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LenBound
import Definitions.hex_00.hex_49.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColAssembly
import Theorems.hex_48.hex_c7.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_ColAsm_len_chain
import Theorems.hex_f0.hex_bf.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_ColAsm_len_bound
import Theorems.hex_53.hex_8d.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_ColAsm_sub_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
open ColAsm
namespace Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
theorem _root_.solution : ColAssembly := by
  intro O _ _ _ M _ _ _ _ ℓ P k F gen m e e' L hF0 hF hgen hG hN hk
  have hchain := len_chain P k F hF0 hF
  have hlast := sub_gen ℓ e (F k) P hk
  have hterm : ∀ i ∈ Finset.range k, Module.length O (↥(F i) ⧸ (F (i + 1) ⊔ P).comap (F i).subtype) ≤
      (if i ∈ gen then ((m * e' : ℕ) : ℕ∞) else (L : ℕ∞)) * Module.length O (O ⧸ Ideal.span {ℓ}) := by
    intro i hi
    rw [Finset.mem_range] at hi
    split_ifs with hig
    · obtain ⟨⟨s, hs, hsF, hFs⟩, hl⟩ := hG i hig
      have hZ : Submodule.span O (s : Set M) ⊔ F (i + 1) = F i :=
        le_antisymm (sup_le (Submodule.span_le.2 hsF) (hF i hi)) hFs
      have h1 := len_bound ℓ m e' (F i) (F (i + 1)) (F (i + 1) ⊔ P) s hs hZ le_sup_left hl
      calc _ ≤ (m : ℕ∞) * (e' : ℕ∞) * Module.length O (O ⧸ Ideal.span {ℓ}) := h1
        _ = ((m * e' : ℕ) : ℕ∞) * Module.length O (O ⧸ Ideal.span {ℓ}) := by push_cast; ring
    · exact hN i hi hig
  have hcount : ∑ i ∈ Finset.range k, (if i ∈ gen then ((m * e' : ℕ) : ℕ∞) else (L : ℕ∞)) =
      ((gen.card * m * e' + (k - gen.card) * L : ℕ) : ℕ∞) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hgen]
    have hsd : (Finset.range k).filter (fun i => i ∉ gen) = Finset.range k \ gen := by
      ext x
      simp [Finset.mem_sdiff]
    rw [hsd, Finset.card_sdiff, Finset.inter_eq_left.2 hgen, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hsum : ∑ i ∈ Finset.range k, Module.length O (↥(F i) ⧸ (F (i + 1) ⊔ P).comap (F i).subtype) ≤
      ((gen.card * m * e' + (k - gen.card) * L : ℕ) : ℕ∞) * Module.length O (O ⧸ Ideal.span {ℓ}) := by
    calc _ ≤ ∑ i ∈ Finset.range k, (if i ∈ gen then ((m * e' : ℕ) : ℕ∞) else (L : ℕ∞)) *
          Module.length O (O ⧸ Ideal.span {ℓ}) := Finset.sum_le_sum hterm
      _ = _ := by rw [← Finset.sum_mul, hcount]
  calc Module.length O (M ⧸ P) ≤ _ := hchain
    _ ≤ ((gen.card * m * e' + (k - gen.card) * L : ℕ) : ℕ∞) * Module.length O (O ⧸ Ideal.span {ℓ}) +
        ((Module.finrank O M * e : ℕ) : ℕ∞) * Module.length O (O ⧸ Ideal.span {ℓ}) := add_le_add hsum hlast
    _ = _ := by push_cast; ring
end Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
