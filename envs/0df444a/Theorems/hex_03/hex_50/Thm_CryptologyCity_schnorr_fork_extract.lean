-- Prove2me | Theorems.hex_03.hex_50.Thm_CryptologyCity_schnorr_fork_extract
-- name    : CryptologyCity.schnorr_fork_extract
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T23:22:39.463252+00:00
-- url     : https://prove2.me/theorems/03503cd1-a3da-510a-8d29-cf0a912c17fa
-- title:
--   Extraction from a fork of the Schnorr simulation
-- statement:
--   Let $p$ be prime and let $g$ generate a group $G$ of order $p$. Let $M$ be a message type with decidable equality and let $C \subseteq \mathbb Z_p$ be nonempty. Let $x \in \mathbb Z_p$, a forger program $P$, signing coins $\sigma$ and answer vectors $h, h' \in \mathbb Z_p^{q_H + 1}$ be given, and let $J \le q_H$. If the simulation on public key $g^x$ with answers $h$ returns $(J, y, e, s)$, the simulation with answers $\tilde h$ ($\tilde h_i = h_i$ for $i < J$, $\tilde h_i = h'_i$ for $i \ge J$) returns $(J, y', e', s')$, and $h_J \ne h'_J$, then $y' = y$, $e \ne e'$ and $(s - s')(e - e')^{-1} = x$.
-- source:
--   Cryptology City, DLOG ⇒ Schnorr signatures, https://cryptology.city/Reductions/dlog-and-rom-to-schnorr-signatures-sch91 (Sketch: two forgeries (R, c, s), (R, c', s') with c ≠ c' give x = (s − s')/(c − c')). Cryptology City, Forking lemma, https://cryptology.city/Folklore/forking-lemma (Application to Fiat–Shamir signatures).

import Definitions.hex_4e.hex_fe.Def_CryptologyCity_SchnorrROM
open scoped ENNReal

namespace CryptologyCity

theorem schnorr_fork_extract {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M]
    (g : G) (p : ℕ) [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (x : ZMod p) (qH : ℕ)
    (P : SigProg G M p) (σs : List (ZMod p × ZMod p)) (h h' : Fin (qH + 1) → ZMod p)
    (J : ℕ) (hJ : J < qH + 1) (y y' : G × M) (e s e' s' : ZMod p)
    (h₁ : schnorrSimForge g (g ^ x.val) P σs (List.ofFn h) = some (J, y, e, s))
    (h₂ : schnorrSimForge g (g ^ x.val) P σs
      (List.ofFn fun i => if i.val < J then h i else h' i) = some (J, y', e', s'))
    (hne : h ⟨J, hJ⟩ ≠ h' ⟨J, hJ⟩) :
    y' = y ∧ e ≠ e' ∧ (s - s') * (e - e')⁻¹ = x := by sorry

end CryptologyCity
