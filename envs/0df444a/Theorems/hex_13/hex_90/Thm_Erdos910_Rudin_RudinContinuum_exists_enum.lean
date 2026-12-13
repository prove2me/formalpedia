-- Prove2me | Theorems.hex_13.hex_90.Thm_Erdos910_Rudin_RudinContinuum_exists_enum
-- name    : Erdos910.Rudin.RudinContinuum.exists_enum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:32.963637+00:00
-- url     : https://prove2.me/theorems/139016f3-7c58-552b-bda7-e849889af0b8
-- title:
--   Under CH the targets can be listed in order type ω₁
-- statement:
--   $R$ is a `RudinContinuum`: the abstract interface that §3–4 of Rudin's paper use about the continuum of §1–2 (an indecomposable continuum $I$ with its sections, strips, families $G(S)$, special points, and Lemmas 1–4). Suppose the space is separable with $|E| \le \mathfrak c$, and assume CH, $\aleph_1 = \mathfrak c$. Then there is $g : \mathrm{Ordinal} \to \mathrm{Tgt}$ such that every target $t$ occurs as $g(\alpha)$ for some $\alpha < \omega_1$.
--
--   _Role:_ the only place where the continuum hypothesis is used.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Construction.lean#L86-L99

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction

open Set Metric Topology Cardinal Ordinal Order
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.RudinContinuum
variable {E : Type} [MetricSpace E] (R : RudinContinuum E)

theorem Erdos910.Rudin.RudinContinuum.exists_enum [TopologicalSpace.SeparableSpace E] (hE : #E ≤ 𝔠) (hCH : (ℵ₁ : Cardinal.{0}) = 𝔠) :
    ∃ g : Ordinal.{0} → R.Tgt, ∀ t, ∃ α < ω₁, g α = t := by sorry
