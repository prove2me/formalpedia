-- Prove2me | solution 1 for P2M_PositivityTheory_KB_AffineStabilizerVanishing_mem_Gq_iff__4cb89c9760e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:24:05.365308+00:00
-- url     : https://prove2.me/submissions/f0e184b9-f4b7-4d50-8077-6a10d98a674a

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_97.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PermMatrixMulApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution (N : ℕ) (π : 𝓞 L) (hπ : π ≠ 0) (γ : Gm L N) :
    γ ∈ Gq (toK L N) (qel L N π hπ) ↔ ∃ δ : Gm L N, toK L N δ * qel L N π hπ = qel L N π hπ * toK L N γ := by
  constructor
  · intro h
    obtain ⟨x, ⟨δ, rfl⟩, hx⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 h)
    refine ⟨δ, ?_⟩
    have hx' : (qel L N π hπ)⁻¹ * toK L N δ * qel L N π hπ = toK L N γ := by
      simpa [MulAut.conj_apply] using hx
    rw [← hx']
    group
  · rintro ⟨δ, h⟩
    refine Subgroup.mem_comap.2 (Subgroup.mem_map.2 ⟨toK L N δ, ⟨δ, rfl⟩, ?_⟩)
    show (MulAut.conj (qel L N π hπ)⁻¹) (toK L N δ) = toK L N γ
    rw [MulAut.conj_apply, inv_inv, mul_assoc, h]
    group
end PositivityTheory.KB.AffineStabilizerVanishing
