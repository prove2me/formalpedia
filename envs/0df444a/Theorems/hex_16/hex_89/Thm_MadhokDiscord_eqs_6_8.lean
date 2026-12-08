-- Prove2me | Theorems.hex_16.hex_89.Thm_MadhokDiscord_eqs_6_8
-- name    : MadhokDiscord.eqs_6_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:31.237674+00:00
-- url     : https://prove2.me/theorems/16896f35-f6d0-516c-8aeb-8bc2fd0f16ea
-- title:
--   Eqs. (6)-(8) — adjoining an ancilla and a unitary on $BC$ keeps $S(A|\cdot)$ and $I(A:\cdot)$; discarding $C$ lowers $I(A:B)$ and raises $S(A|B)$
-- statement:
--   Let $\rho_{AB}$ be a density matrix, $C$ a finite system with a pure basis state $|0\rangle$, $U$ any unitary on $B\otimes C$, $\rho_{ABC}=\rho_{AB}\otimes|0\rangle\langle0|$ and $\rho'_{AB'C'}=(I_A\otimes U)\rho_{ABC}(I_A\otimes U)^\dagger$. Then $S(A,B)=S(A,BC)$; $I(A:BC)=I(A:B)$; $I(A':B'C')=I(A:BC)$;
--   $$S(A|B)=S(A)-I(A:B)=S(A)-I(A:BC)=S(A|BC);\qquad(6)$$
--   $S(A'|B'C')=S(A|B)$; and after discarding $C$,
--   $$I(A':B')\le I(A':B'C')=I(A:B),\qquad(7)$$
--   $$S(A'|B')\ge S(A'|B'C')=S(A|B).\qquad(8)$$
--
--   Differences from the source:
--   - encoding: C initially in a pure state |0⟩ → C in a basis state |c₀⟩ for an arbitrary c₀ : C; reason: every unit vector of C is V|c₀⟩ for a unitary V on C, and (I_B ⊗ V) is absorbed into the arbitrary unitary U on BC, so the same family of states ρ′ arises
-- source:
--   Madhok, Datta, Interpreting quantum discord through quantum state merging, arXiv:1008.4135v2, Eqs., p. 2

import Definitions.hex_56.hex_b9.Def_MadhokDiscord_Ancilla

namespace MadhokDiscord

/-- **Eqs. (6)-(8)** (Madhok, Datta, arXiv:1008.4135v2, pp. 2-3): adjoining an ancilla `C` in a
pure state `|0⟩` and applying any unitary `U` on `B ⊗ C` leaves the merging cost and the mutual
information unchanged; discarding `C` afterwards can only lower `I(A:B)` and raise `S(A|B)`.

With `ρ_ABC = ρ_AB ⊗ |c₀⟩⟨c₀|` and `ρ′ = (I_A ⊗ U) ρ_ABC (I_A ⊗ U)†` (states of `A | BC`), and
`ρ′_{AB′} = Tr_C ρ′`:
`S(A,B) = S(A,BC)`; `I(A:BC) = I(A:B)`; `I(A′:B′C′) = I(A:BC)`;
Eq. (6): `S(A|B) = S(A) − I(A:B)`, `S(A|BC) = S(A) − I(A:BC)` and `S(A|B) = S(A|BC)`;
`S(A′|B′C′) = S(A|B)`;
Eq. (7): `I(A′:B′) ≤ I(A′:B′C′)` and `I(A′:B′) ≤ I(A:B)`;
Eq. (8): `S(A′|B′) ≥ S(A′|B′C′)` and `S(A′|B′) ≥ S(A|B)`. -/
theorem eqs_6_8 {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (c₀ : C) (U : Matrix (B × C) (B × C) ℂ) (hU : U ∈ Matrix.unitaryGroup (B × C) ℂ) :
    QAlgorithms.vnEntropy (appendAncilla ρ c₀) = QAlgorithms.vnEntropy ρ ∧
    DattaDiscord.mutualInfo (appendAncilla ρ c₀) = DattaDiscord.mutualInfo ρ ∧
    DattaDiscord.mutualInfo (applyOnBC U (appendAncilla ρ c₀)) =
      DattaDiscord.mutualInfo (appendAncilla ρ c₀) ∧
    -- Eq. (6)
    condEntropy ρ = QAlgorithms.vnEntropy (QAlgorithms.traceRight ρ) - DattaDiscord.mutualInfo ρ ∧
    condEntropy (appendAncilla ρ c₀) =
      QAlgorithms.vnEntropy (QAlgorithms.traceRight ρ) -
        DattaDiscord.mutualInfo (appendAncilla ρ c₀) ∧
    condEntropy (appendAncilla ρ c₀) = condEntropy ρ ∧
    condEntropy (applyOnBC U (appendAncilla ρ c₀)) = condEntropy ρ ∧
    -- Eq. (7)
    DattaDiscord.mutualInfo (traceOutLast (applyOnBC U (appendAncilla ρ c₀))) ≤
      DattaDiscord.mutualInfo (applyOnBC U (appendAncilla ρ c₀)) ∧
    DattaDiscord.mutualInfo (traceOutLast (applyOnBC U (appendAncilla ρ c₀))) ≤
      DattaDiscord.mutualInfo ρ ∧
    -- Eq. (8)
    condEntropy (applyOnBC U (appendAncilla ρ c₀)) ≤
      condEntropy (traceOutLast (applyOnBC U (appendAncilla ρ c₀))) ∧
    condEntropy ρ ≤ condEntropy (traceOutLast (applyOnBC U (appendAncilla ρ c₀))) := by sorry

end MadhokDiscord
