-- Prove2me | Theorems.hex_42.hex_3e.Thm_RealTsirelson_proposition_20
-- name    : RealTsirelson.proposition_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:22.440282+00:00
-- url     : https://prove2.me/theorems/423e9e05-1adb-551b-bb4e-233f5081e13e
-- title:
--   Proposition 20 — superselected finite protocols have locality-preserving, context-independent RQT realizations (corrected: "Theorem 19" → Definition 19)
-- statement:
--   **Proposition 20 (finite protocols).** There is one assignment of quantum components to real components, fixed before any protocol and acting component by component: a state map (seeing only the number of subsystems, their spaces and the state), an effect map (seeing only the local space and the effect) and a block-channel map (seeing only the block, its input and output spaces and the block channel). It sends states to real states, POVMs to real POVMs and CPTP block channels to real CPTP block channels; it sends $G$-invariant states and effects to states and effects invariant under the realified on-site action $\bigotimes_i\Gamma(U_i(g))$, and $G$-equivariant block channels to block channels equivariant under it, for every group $G$. For every finite-dimensional protocol superselected by a group $G$ (Definition 19), the real protocol built from these components, with the same partitions in every round and the real block channels combined by the Kronecker product over the same blocks, gives the same outcome probabilities $p(\boldsymbol a|\boldsymbol x)$ for all settings and outcomes. This is (i) equal probabilities, (ii) the same locality structure and (iii) a component-wise, context-independent assignment.
--
--   Differences from the source:
--   - correction: "superselected quantum protocol as in Theorem 19" → protocols superselected in the sense of Definition 19; reason: typo: 19 is a Definition (p. 33); no Theorem 19 exists
--   - reading: "the same joint and conditional outcome probabilities at every round" → equality of $p(\boldsymbol a|\boldsymbol x)$ for all settings and outcomes of the final measurement; reason: under the simplifications of Section 4.2.1 (p. 32) only the last round is measured; earlier rounds are channels with no outcomes
--   - reading: protocols of Section 4.2.1 and Definition 19 (Eqs. (143)–(149c)) → `FinProtocol`: initial state, rounds of block channels over partitions (Kronecker product over blocks), final local POVMs; (149c) with $P^{(t)}_k$, $P^{(t-1)}_k$ read as the block's output and input systems; reason: the source's model with its stated simplifications; the superscripts in (149c) refer to the block before and after the round
--   - reading: "component-wise and context-independent assignment" (iii), "same prescribed locality structure" (ii) → maps $\Phi_0,\Phi_F,\Phi_E$ quantified before the protocol, each seeing only its component, and real round channels built over the same partitions; reason: the definition on p. 33: the image depends only on the map and its declared blocks; parallel composites are assigned from their components
--   - generalization: an RQT realization with (i)–(iii) → also: the images of $G$-invariant states and effects and of $G$-equivariant block channels are invariant (equivariant) under the realified on-site action $\bigotimes_i\Gamma(U_i(g))$, for every group $G$; reason: the proof applies Theorem 17 locally, which gives these properties; dropping the extra conjuncts gives the source's claim
--   - generalization: $G$ a Lie or finite group, $n\ge1$ subsystems, nonempty blocks → any group, any $n\in\mathbb N$, blocks possibly empty; reason: the source's protocols are among those covered; an empty block carries the trivial one-dimensional space
--   - encoding: probabilities $\operatorname{Tr}[\cdots]$ of the QT protocol → $\operatorname{Re}\operatorname{Tr}[\cdots]$; reason: the trace is real for a state and a product of effects
-- source:
--   arXiv:2610.06767v1, Proposition 20, p. 34

import Mathlib
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_b3.hex_6e.Def_RealQT_AdaptiveProtocol
import Definitions.hex_ab.hex_12.Def_RealTsirelson_FinProtocol

open scoped Kronecker Matrix ComplexOrder

namespace RealTsirelson

/-- **Proposition 20** (finite protocols, arXiv:2610.06767v1, p. 34). There is one assignment of
QT components to RQT components, fixed before any protocol and component-wise (iii): a state map
`Φ0` (seeing only the number of subsystems, their spaces and the state), an effect map `ΦF`
(seeing only the local space and the effect) and a block-channel map `ΦE` (seeing only the block,
its input and output spaces and the block channel). It sends states to real states, POVMs to real
POVMs and CPTP block channels to real CPTP block channels; it sends `G`-invariant states and
effects to states and effects invariant under the realified on-site action `⊗_i Γ(U_i(g))`, and
`G`-equivariant block channels to block channels equivariant under it. For every finite protocol
superselected by a group `G` (Definition 19), the real protocol built from these components over
the same partitions (ii) gives the same outcome probabilities `p(a|x)` for all settings and
outcomes (i). -/
theorem proposition_20 :
    ∃ (Φ0 : (n : ℕ) → (κ : Fin n → Type) →
          Matrix (∀ i, κ i) (∀ i, κ i) ℂ → Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ)
      (ΦF : (κ : Type) → Matrix κ κ ℂ → Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ)
      (ΦE : RealQT.ChannelMapFamily),
      (∀ (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
          (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ),
          RealQT.IsDensity ρ → RealQT.IsDensity (Φ0 n κ ρ)) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (α : Type) [Fintype α] (E : α → Matrix κ κ ℂ),
          RealQT.IsPOVM E → RealQT.IsPOVM (fun a => ΦF κ (E a))) ∧
      (∀ (F : Type) [Fintype F] [DecidableEq F] (κin κout : F → Type)
          [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)]
          [∀ i, Fintype (κout i)] [∀ i, DecidableEq (κout i)]
          (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ),
          RealQT.IsCPTP E → RealQT.IsCPTP (ΦE F κin κout E)) ∧
      (∀ (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
          (G : Type) [Group G] (U : ∀ i, G →* Matrix.unitaryGroup (κ i) ℂ)
          (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ), RealQT.IsDensity ρ →
          (∀ g, kronPi (fun i => (U i g : Matrix (κ i) (κ i) ℂ)) * ρ *
              star (kronPi (fun i => (U i g : Matrix (κ i) (κ i) ℂ))) = ρ) →
          ∀ g, kronPi (fun i => RealQT.stdMap (U i g : Matrix (κ i) (κ i) ℂ)) * Φ0 n κ ρ *
              (kronPi (fun i => RealQT.stdMap (U i g : Matrix (κ i) (κ i) ℂ)))ᵀ = Φ0 n κ ρ) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (G : Type) [Group G]
          (U : G →* Matrix.unitaryGroup κ ℂ) (E : Matrix κ κ ℂ), RealQT.IsEffect E →
          (∀ g, (U g : Matrix κ κ ℂ) * E * star (U g : Matrix κ κ ℂ) = E) →
          ∀ g, RealQT.stdMap (U g : Matrix κ κ ℂ) * ΦF κ E *
              (RealQT.stdMap (U g : Matrix κ κ ℂ))ᵀ = ΦF κ E) ∧
      (∀ (F : Type) [Fintype F] [DecidableEq F] (κin κout : F → Type)
          [∀ i, Fintype (κin i)] [∀ i, DecidableEq (κin i)]
          [∀ i, Fintype (κout i)] [∀ i, DecidableEq (κout i)]
          (G : Type) [Group G] (Uin : ∀ i, G →* Matrix.unitaryGroup (κin i) ℂ)
          (Uout : ∀ i, G →* Matrix.unitaryGroup (κout i) ℂ)
          (E : Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ),
          RealQT.IsCPTP E →
          (∀ g Y, E (kronPi (fun i => (Uin i g : Matrix (κin i) (κin i) ℂ)) * Y *
                star (kronPi (fun i => (Uin i g : Matrix (κin i) (κin i) ℂ)))) =
              kronPi (fun i => (Uout i g : Matrix (κout i) (κout i) ℂ)) * E Y *
                star (kronPi (fun i => (Uout i g : Matrix (κout i) (κout i) ℂ)))) →
          ∀ g Y, ΦE F κin κout E
              (kronPi (fun i => RealQT.stdMap (Uin i g : Matrix (κin i) (κin i) ℂ)) * Y *
                (kronPi (fun i => RealQT.stdMap (Uin i g : Matrix (κin i) (κin i) ℂ)))ᵀ) =
            kronPi (fun i => RealQT.stdMap (Uout i g : Matrix (κout i) (κout i) ℂ)) *
                ΦE F κin κout E Y *
              (kronPi (fun i => RealQT.stdMap (Uout i g : Matrix (κout i) (κout i) ℂ)))ᵀ) ∧
      ∀ (n T : ℕ) (P : FinProtocol n T) (G : Type) [Group G] (U : P.LocalReps G),
        P.IsQT → P.IsSuperselected U →
          ∀ (x : ∀ i, P.X i) (a : ∀ i, P.A i (x i)),
            P.rqtProb ΦE ΦF (Φ0 n (fun i => Fin (P.dim 0 i)) P.ρ0) x a = P.qtProb x a := by sorry

end RealTsirelson
