-- Prove2me | Theorems.hex_01.hex_83.Thm_YardMAC_Degradable_section_11_1_complement
-- name    : YardMAC.Degradable.section_11_1_complement
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:40.818022+00:00
-- url     : https://prove2.me/theorems/0183df19-e39a-5a6d-aa41-cc40ef556b1c
-- title:
--   Section 11.1 — an isometric extension of an instrument, and its complement is an instrument
-- statement:
--   Let $S$ be a finite set, $p$ a probability vector on $S$, and $U_s:A'\to BE'$ isometric extensions of channels $\mathcal N_s$ (one environment $E'$ for all $s$). Let $\mathcal N(\tau)=\sum_sp(s)|s\rangle\langle s|_S\otimes\mathcal N_s(\tau)$ be the instrument $A'\to SB$, and $U=\sum_s\sqrt{p(s)}\,|s\rangle_S|s\rangle_{E''}\otimes U_s:A'\to(SB)(E''E')$ with $E''$ a copy of $S$. Then:
--   1. $U$ is an isometry, $U^\dagger U=1_{A'}$;
--   2. $U$ is an isometric extension of $\mathcal N$: $\operatorname{Tr}_{E''E'}U\tau U^\dagger=\mathcal N(\tau)$ for every operator $\tau$;
--   3. its complementary channel is an instrument: $\operatorname{Tr}_{SB}U\tau U^\dagger=\sum_sp(s)|s\rangle\langle s|_{E''}\otimes\mathcal N^c_s(\tau)$, with $\mathcal N^c_s=\operatorname{Tr}_BU_s(\cdot)U_s^\dagger$ complementary to $\mathcal N_s$;
--   4. every channel complementary to $\mathcal N$ is this instrument up to a partial isometry on the environment: for every isometric extension $W:A'\to(SB)F$ of $\mathcal N$ there is $V:E''E'\to F$ with $VV^\dagger V=V$ and $\operatorname{Tr}_{SB}W\tau W^\dagger=V\bigl(\sum_sp(s)|s\rangle\langle s|\otimes\mathcal N_s^c(\tau)\bigr)V^\dagger$ for every $\tau$.
--
--   Differences from the source:
--   - reading: "every channel N^c : A′ → E which is complementary to N is an instrument as well" → clauses 3 and 4: the complement of the constructed U is the instrument Σ_s p(s)|s⟩⟨s| ⊗ N^c_s, and the complement of any isometric extension W of N equals V(·)V† of it for a partial isometry V (V V† V = V); reason: complements are determined only up to a partial isometry on the environment; an isometry E″E′ → F need not exist: for S = {0, 1}, p = (1, 0), E′ one-dimensional and N_0 = id, N has a one-dimensional environment F, and there is no isometry from the 2-dimensional E″E′ into F
--   - encoding: U_s : A′ → E′B and E = E′E″ → U s : Matrix (B × E′) A′ ℂ (output first) and environment E″ × E′ = S × E′; reason: reordering of tensor factors
-- source:
--   arXiv:quant-ph/0506050v1, Section 11.1 (complement of an instrument), pp. 139–140

import Mathlib
import Definitions.hex_33.hex_84.Def_YardMAC_Degradable_Channels

noncomputable section

namespace YardMAC.Degradable

open QAlgorithms
open scoped Matrix

/-- §11.1 (complement of an instrument), pp. 139–140 (PDF 148–149). Let
`N(τ) = ∑ₛ p(s)|s⟩⟨s|_S ⊗ Nₛ(τ)` be an instrument, `p` a probability vector on the finite set `S`,
with isometric extensions `Uₛ : A′ → BE′` of the `Nₛ` (common environment `E′`). Then
`U = ∑ₛ √p(s) |s⟩_S|s⟩_{E″} ⊗ Uₛ : A′ → (SB)(E″E′)` (`E″ ≅ S`)
1. is an isometry;
2. is an isometric extension of `N`: `Tr_E U(τ)U† = N(τ)`;
3. has complement `Tr_{SB} U(τ)U† = ∑ₛ p(s)|s⟩⟨s|_{E″} ⊗ N^c_s(τ)`, `N^c_s = Tr_B Uₛ(·)Uₛ†`,
   again an instrument;
4. every complementary channel of `N` is this instrument up to a partial isometry on the
   environment: for every isometric extension `W : A′ → (SB)F` of `N` there is `V : E″E′ → F`
   with `V V† V = V` and `Tr_{SB} W(τ)W† = V (∑ₛ p(s)|s⟩⟨s| ⊗ N^c_s(τ)) V†` for every `τ`. -/
theorem section_11_1_complement {A' S B E' : Type*} [Fintype A'] [DecidableEq A'] [Fintype S]
    [DecidableEq S] [Fintype B] [DecidableEq B] [Fintype E'] [DecidableEq E']
    (p : S → ℝ) (hp : IsProbVector p) (U : S → Matrix (B × E') A' ℂ)
    (hU : ∀ s, IsIsometry (U s)) :
    IsIsometry (instrumentIso p U) ∧
    (∀ τ : Matrix A' A' ℂ,
      isoChannel (instrumentIso p U) τ = instrument p (fun s => isoChannel (U s)) τ) ∧
    (∀ τ : Matrix A' A' ℂ,
      isoComplement (instrumentIso p U) τ = instrument p (fun s => isoComplement (U s)) τ) ∧
    (∀ (F : Type*) [Fintype F] [DecidableEq F] (W : Matrix ((S × B) × F) A' ℂ),
      IsIsometry W →
      (∀ τ : Matrix A' A' ℂ, isoChannel W τ = instrument p (fun s => isoChannel (U s)) τ) →
      ∃ V : Matrix F (S × E') ℂ, V * Vᴴ * V = V ∧
        ∀ τ : Matrix A' A' ℂ,
          isoComplement W τ = V * instrument p (fun s => isoComplement (U s)) τ * Vᴴ) := by sorry

end YardMAC.Degradable
