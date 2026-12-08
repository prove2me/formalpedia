-- Prove2me | Theorems.hex_19.hex_5b.Thm_CovariantLearning_theorem_5
-- name    : CovariantLearning.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:31.118057+00:00
-- url     : https://prove2.me/theorems/195bb645-8a85-5d81-b2aa-250fd304a5a6
-- title:
--   Theorem 5 — the Fig. 2(a) circuit implements the random dilation superchannel Λ^{⊗n} ↦ Ω_{G,n}(Λ) for finite G
-- statement:
--   **Theorem 5** (random covariant dilation circuit), arXiv:2609.39280v1, p. 18. For a finite group `G`, the circuit of Fig. 2(a) with the slot filled by `n` parallel calls `Λ^{⊗n}` implements `Ω_{G,n}(Λ)` for every `G`-covariant channel `Λ`. The Fourier transform and the generalized Schur transform are those of the representation `Ū₁ ⊗ U₂` on `Ī ⊗ O` (every consistent choice).
--
--   Differences from the source:
--   - generalization: the circuit uses the fixed induced little-group matrices γ_α of Eq. (75) in QFT_{Wr_n} and the generalized Schur transform built from them → the identity is stated for every complete system of irreducible matrices η of Wr_n and every Schur transform adapted to the same matrices; reason: the paper's choice is one such consistent pair; the proof uses only Schur orthogonality and the consistency
--   - encoding: Fig. 1/2: τ_{Ū_α} prepared conditioned on α, Fourier index j discarded → the label is dephased before preparing τ, and the padded index j is traced (indices compared as integers); reason: the state is block diagonal in α at that point (Eq. (85)), so coherent and incoherent conditioning give the same output
--   - encoding: tensor factors ordered as written → the n-fold space has basis Fin n → ι; E^{⊗n} ⊗ H^{⊗n} (resp. E^{⊗n} ⊗ O^{⊗n}) ordering of Ω_{G,n}; reason: reordering of tensor factors; Eq. (79) groups E^{⊗n} ⊗ H^{⊗n}
--   - encoding: the normalized Haar measure on U_G(H) (resp. on W_G) → the (chosen) probability measure concentrated on the subgroup and invariant under its left translations (resp. its image under the multiplicity isometries); reason: it exists and is unique for compact groups, so it is the Haar measure
--   - encoding: Ω_{G,n}(Λ) = E_{W∼Dil_G(Λ)}[W^{⊗n}(·)W^{†⊗n}] with the pushforward Haar measure on Pur_G(J_Λ) → the average over W = (V̄ ⊗ 1_O) W_can, V Haar random in U_G(Ī ⊗ O) for Ū₁ ⊗ U₂, W_can the dilation of the canonical purification (Eq. (91)); equality as maps on all inputs; reason: this is the paper's pushforward (Eqs. (97)-(98))
-- source:
--   arXiv:2609.39280v1, Theorem 5, p. 18

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_34.hex_c5.Def_CovariantLearning_Wreath

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Theorem 5** (random covariant dilation circuit), arXiv:2609.39280v1, p. 18. For a finite
group `G`, the circuit of Fig. 2(a) with the slot filled by `n` parallel calls `Λ^{⊗n}` implements
`Ω_{G,n}(Λ)` for every `G`-covariant channel `Λ`. The Fourier transform and the generalized Schur
transform are those of the representation `Ū₁ ⊗ U₂` on `Ī ⊗ O` (every consistent choice). -/
theorem theorem_5 {G : Type} [Group G] [Fintype G] [DecidableEq G] {ι κ : Type} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (U₁ : G →* UMat ι) (U₂ : G →* UMat κ) (n : ℕ)
    {Ξ : Type} [Fintype Ξ] [DecidableEq Ξ] (dims u : Ξ → ℕ)
    (η : ∀ ξ, Wr G n → Matrix (Fin (dims ξ)) (Fin (dims ξ)) ℂ)
    (Usch : Matrix (IsoIdx Ξ dims u) (Fin n → ι × κ) ℂ) (hη : IsWrIrrepSystem dims η)
    (hS : IsAdaptedSchur (wrRep (choiRep (rm U₁) (rm U₂)) n) dims u η Usch) (Λ : LMap ι κ)
    (hΛ : Λ ∈ covChan (rm U₁) (rm U₂)) :
    ∀ X : Matrix (Fin n → ι) (Fin n → ι) ℂ,
      dilSuperCircuit (rm U₁) (rm U₂) dims u η Usch (tensorPowMap n Λ) X =
        OmegaChan (rm U₁) (rm U₂) n Λ X := by sorry

end CovariantLearning
