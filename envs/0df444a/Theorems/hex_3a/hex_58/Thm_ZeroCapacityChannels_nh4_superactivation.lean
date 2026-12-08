-- Prove2me | Theorems.hex_3a.hex_58.Thm_ZeroCapacityChannels_nh4_superactivation
-- name    : ZeroCapacityChannels.nh4_superactivation
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:45:59.882792+00:00
-- url     : https://prove2.me/theorems/3a58b244-d0ab-5fcf-b9f8-d572935c9ea8
-- title:
--   Four-dimensional superactivation for the printed $N_H^{(4)}$ — $Q(N_H^{(4)}\otimes A_e^{(4)})\ge I_c(N_H^{(4)}\otimes A_e^{(4)},\rho^{AC})>0.01$
-- statement:
--   Let $N_H^{(4)}$ be the printed channel of SOM p. 4, and $A_e^{(4)}$ the 50% erasure channel with four-dimensional input $C=C_1C_2$. Then there is a state $\rho^{AC}$ with
--   $$Q(N_H^{(4)}\otimes A_e^{(4)})\ \ge\ I_c(N_H^{(4)}\otimes A_e^{(4)},\rho^{AC})\ >\ 0.01 .$$
--
--   **Source note** This is stated for the printed Kraus list. A numerical local maximization of $I_c(N_H^{(4)}\otimes A_e^{(4)},\cdot)$ over all states finds no value above $\approx0$. The claim therefore appears false as printed.
--
--   Differences from the source:
--   - reading: Ic(N ⊗ Ae, ρ^{AC}) with N written for N_H → coherentInfo (tensorChannel NH4 (halfErasure (Fin 2 × Fin 2))) ρ; reason: the sentence is about N_H^(4) (the line before names it); 'N' is the generic channel letter of the Theorem above
--   - encoding: four-dimensional input C → C = Fin 2 × Fin 2 (C = C1C2, as on SOM p. 5); reason: the same four-dimensional space
--   - reading: Q(N), 'the best known expression … the regularization of Q(1)': Q(N) = lim_n (1/n) Q(1)(N^{×n}) → Q N := sup_{n≥1} Q1(N^{⊗n})/n, with Q1 the supremum of Ic over input density matrices; reason: the paper uses the regularized formula (refs 8-10) and never the operational definition; the sequence is superadditive, so the limit equals the supremum (Fekete)
--   - encoding: a quantum channel N with input A, output B and environment E → WildeQIT.QChannel Kraus family (finite index ι, Σ K†K = I); E is the Kraus index of the Kraus-built Stinespring isometry Σ_k K_k ⊗ |k⟩; reason: every finite-dimensional channel has a Kraus form, and all Stinespring environments give the same entropies; same instances
--   - encoding: a 50% erasure channel A_e with input C of dimension d → halfErasure C: Kraus operators (1/√2)Σ_x|x⟩⟨x| into C and (1/√2)|e⟩⟨j|, output Option C (none = erasure flag |e⟩); reason: the standard 50% erasure channel ρ ↦ ½ρ ⊕ ½Tr(ρ)|e⟩⟨e|; Ic does not depend on the Kraus representation
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Four-dimensional superactivation Q(N_H^(4) ⊗ A_e^(4)) > 0.01 (SOM p. 2)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_b9.hex_bd.Def_ZeroCapacityChannels_IsSymmetricChannel
import Definitions.hex_19.hex_25.Def_ZeroCapacityChannels_QA
import Definitions.hex_2d.hex_fa.Def_ZeroCapacityChannels_halfErasure
import Definitions.hex_5a.hex_c4.Def_ZeroCapacityChannels_IsPPTChannel
import Definitions.hex_2d.hex_fc.Def_ZeroCapacityChannels_IsPrivateHorodecki
import Definitions.hex_4d.hex_88.Def_ZeroCapacityChannels_NH4

/-!
Smith, Yard, arXiv:0807.4935v2, SOM p. 2 (PDF 16): "The next section describes a private Horodecki
channel (3) `N_H^(4)` with a four-dimensional input and an ensemble with two rank-two states such
that `I(X; B) − I(X; E) > 0.02`. Therefore, there is an erasure channel `A_e^(4)` with a
four-dimensional input `C` and a state `ρ^{AC}` such that
`Q(N_H ⊗ A_e) ≥ Ic(N ⊗ A_e, ρ^{AC}) > 0.01`."
-/

namespace ZeroCapacityChannels

/-- **Four-dimensional superactivation (SOM p. 2)**, for the printed `N_H^(4)` of SOM p. 4. With
the 50% erasure channel `A_e^(4)` on a four-dimensional input `C = C1C2` there is a state
`ρ^{AC}` with `Q(N_H^(4) ⊗ A_e^(4)) ≥ Ic(N_H^(4) ⊗ A_e^(4), ρ^{AC}) > 0.01`. -/
theorem nh4_superactivation :
    ∃ ρ : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ,
      IsDensity ρ ∧
        (0.01 : ℝ) < coherentInfo (tensorChannel NH4 (halfErasure (Fin 2 × Fin 2))) ρ ∧
        coherentInfo (tensorChannel NH4 (halfErasure (Fin 2 × Fin 2))) ρ ≤
          Q (tensorChannel NH4 (halfErasure (Fin 2 × Fin 2))) := by sorry

end ZeroCapacityChannels
