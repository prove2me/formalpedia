-- Prove2me | Theorems.hex_0d.hex_60.Thm_SharpQCap_lemma_S5
-- name    : SharpQCap.lemma_S5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:02.526652+00:00
-- url     : https://prove2.me/theorems/0d606489-de80-5c10-8897-4f9081078b87
-- title:
--   Lemma S5 — $\langle\Phi_M|(\mathrm{id}_R\otimes\Lambda)(\sigma)|\Phi_M\rangle\le D/M$
-- statement:
--   Let $\Lambda:\bar B\to\hat S$ be a channel with $|\bar B|=D$ and $|\hat S|=|R|=M$, and let $\sigma_{R\bar B}$ be any state. Then
--   $$\langle\Phi_M|(\mathrm{id}_R\otimes\Lambda)(\sigma)|\Phi_M\rangle\le\frac DM.$$
--
--   Differences from the source:
--   - encoding: ⟨Φ_M| (id_R ⊗ Λ)(σ) |Φ_M⟩ → its real part; reason: the overlap is real for the Hermitian output; same value
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Lemma S5, p. 16

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Lemma S5, p. 16:
"Let `Λ : B̄ → Ŝ` be a channel with `|B̄| = D` and `|Ŝ| = |R| = M`, and let `σ_{RB̄}` be any state.
Then `⟨Φ_M| (id_R ⊗ Λ)(σ) |Φ_M⟩ ≤ D/M` (S48)."
-/

namespace SharpQCap

open WildeQIT

/-- **Lemma S5** (dimension bound). -/
theorem lemma_S5 {Bbar : Type} [Fintype Bbar] [DecidableEq Bbar] (M : ℕ)
    (Λ : QChannel Bbar (Fin M)) (σ : Matrix (Fin M × Bbar) (Fin M × Bbar) ℂ)
    (hσ : IsDensityOperator σ) :
    bellOverlap M (refApply Λ (Fin M) σ) ≤ (Fintype.card Bbar : ℝ) / M := by sorry

end SharpQCap
