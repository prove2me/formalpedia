-- Prove2me | Theorems.hex_03.hex_09.Thm_SmithSmolinAddExt_noclone_extension
-- name    : SmithSmolinAddExt.noclone_extension
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:07.719841+00:00
-- url     : https://prove2.me/theorems/0309a141-ee79-52fe-83f1-07f89aa8172a
-- title:
--   Section III.B: an antidegradable channel has a zero-capacity degradable extension $\mathcal T(\rho)=\mathrm{Tr}_{F_2C_2}V\rho V^\dagger$
-- statement:
--   Let $\mathcal N:A\to B$ be antidegradable ($\mathcal D\circ\hat{\mathcal N}=\mathcal N$ for some channel $\mathcal D$), $U:A\to BE$ its isometric extension, $d=\max(d_B,d_E)$, $F_1=F_2=\mathbb C^d$ with $B\subset F_1$, $E\subset F_2$, and
--   $$V|\varphi\rangle=\tfrac1{\sqrt2}U|\varphi\rangle|01\rangle_{C_1C_2}+\tfrac1{\sqrt2}\big(\mathrm{SWAP}_{F_1F_2}U|\varphi\rangle\big)|10\rangle_{C_1C_2}.$$
--   Then $\mathcal T(\rho)=\mathrm{Tr}_{F_2C_2}V\rho V^\dagger$ is a channel from $A$ to $F_1C_1$ which is a degradable extension of $\mathcal N$ — some channel $\mathcal R$ has $\mathcal R\circ\mathcal T=\mathcal N$ ($\mathcal T$ "can be degraded to $\mathcal N$"), $\mathcal T$ is degradable and $Q(\mathcal T)=Q^{(1)}(\mathcal T)$ — and has zero capacity, $Q^{(1)}(\mathcal T)=0$.
--
--   Differences from the source:
--   - encoding: Q(N) = lim_n (1/n) max_φ I_c(N^{⊗n}, φ) (Eq. (1)) → Qcap N = sup_{n ≥ 1} (1/n) Q^(1)(N^{⊗n}); reason: Q^(1)(N^{⊗n}) is superadditive (product inputs) and at most n log₂|B|, so by Fekete's lemma the limit exists and equals the supremum; no default value is involved
--   - encoding: Q^(1)(N) = max_φ I_c(N, φ), I_c defined through a purification (Eqs. (2), (5)) → Q1 N = supremum over density operators φ of S(N(φ)) − S(N̂(φ)), N̂ the complementary channel of the canonical isometric extension, S in bits; reason: for a purification of φ, S(AB) of the output equals S(N̂(φ)) and S(B) = S(N(φ)) (the paper's own form in Eqs. (17), (34)); any isometric extension gives the same entropies; the maximum is attained by compactness
--   - encoding: quantum channels; N = R ∘ T → Kraus-form WildeQIT.QChannel between finite types; N = R ∘ T as equality of the maps on every operator; reason: every finite-dimensional CPTP map has a Kraus form; linear maps that agree on density operators agree on all operators
--   - reading: 'this gives a degradable extension of N, T(ρ) = Tr_{F₂C₂} VρV†, which can be degraded to N'; 'zero-capacity' → there is a Kraus-form channel T whose action is ρ ↦ Tr_{F₂C₂} VρV†, T is a degradable extension of N (the R of Definition 1 is the degrading to N) and Q^(1)(T) = 0; reason: the paper uses 'degrade T to N' for R ∘ T = N (Lemma 9, proof of Theorem 6); zero capacity of an additive extension is Q^(1)(T) = 0 = Q(T); the existence of the Kraus form records that the map is a channel, and degradability and Q^(1) do not depend on the Kraus form
--   - encoding: U an isometric extension, F₁ ⊃ B, F₂ ⊃ E d-dimensional, V : A → F₁F₂C₁C₂ → U the canonical isometric extension (E = Kraus index type), F₁ = F₂ = ℂ^d with basis injections B, E ↪ Fin d, output factors ordered (F₁, C₁) × (F₂, C₂); reason: any two isometric extensions and any two isometric embeddings differ by isometries, which change neither degradability nor entropies; the factor order only relabels the tensor product
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Section III.B (no-cloning bound), PDF p. 2

import Mathlib
import Definitions.hex_e0.hex_9a.Def_SmithSmolinAddExt_Extensions
import Definitions.hex_01.hex_be.Def_SmithSmolinAddExt_NoCloning

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Section III.B
(no-cloning bounds), PDF p. 2.
-/

namespace SmithSmolinAddExt

open WildeQIT

/-- **Section III.B (no-cloning bound)** (arXiv:0712.2471v1, PDF p. 2): "Suppose `N` is antidegradable,
meaning there is a channel `D` such that `D ∘ N̂ = N`. In this case, we can define a zero-capacity
degradable extension of `N` as follows. Let `N` have isometric extension `U : A → BE`,
`d = max(d_B, d_E)`, and `F₁` and `F₂` be `d`-dimensional spaces with `B ⊂ F₁` and `E ⊂ F₂`. Then
define isometry `V : A → F₁F₂C₁C₂` as `V|φ⟩ = (1/√2) U|φ⟩|01⟩ + (1/√2) (SWAP_{F₁F₂} U|φ⟩)|10⟩`.
This gives a degradable extension of `N`, `T(ρ) = Tr_{F₂C₂} V ρ V†`, which can be degraded to `N`."

`U` is the canonical isometric extension and `N̂` its complementary channel. The conclusion: the
map `T` is a channel (it has a Kraus form `T'`), `T'` is a degradable extension of `N` (so some
channel `R` has `R ∘ T = N`, `T` is degradable and `Q(T) = Q^(1)(T)`), and it has zero capacity,
`Q^(1)(T) = 0`. -/
theorem noclone_extension {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) (hN : WildeQIT.QErasure.IsAntidegradable N) :
    ∃ T : QChannel a (Fin (noCloneDim N) × Fin 2),
      (∀ ρ : Matrix a a ℂ, T.apply ρ = noCloneMap N ρ) ∧ IsDegradableExtension T N ∧ Q1 T = 0 := by sorry

end SmithSmolinAddExt
