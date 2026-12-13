-- Prove2me | Theorems.hex_14.hex_dc.Thm_Erdos910_Rudin_RudinSeq_I_subset_of_forall_link
-- name    : Erdos910.Rudin.RudinSeq.I_subset_of_forall_link
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:33.145388+00:00
-- url     : https://prove2.me/theorems/14dcf82f-6c82-5870-9b13-840645f405b0
-- title:
--   A closed set meeting all links contains I
-- statement:
--   $Q$ is a sequence of chains $\Gamma_0, \Gamma_1, \dots$ with Rudin's properties 1.2 (1)–(5) (`RudinSeq`): each $\Gamma_{n+1}^*$ lies in the interior of $\Gamma_n^*$, its links refine those of $\Gamma_n$, and the chains have the cyclic types $(a,b,c), (b,c,a), (c,a,b), \dots$. Its continuum is $I = \bigcap_n \Gamma_n^*$. Let $C$ be closed and suppose that for every $N$ there is $n \ge N$ such that $C$ meets every link of $\Gamma_n$. Then
--   $$I \subseteq C.$$
--
--   _Role:_ the density argument behind indecomposability of $I$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Indec.lean#L227-L240

import Mathlib
import Definitions.hex_1c.hex_df.Def_Rudin_Continuum_Indec

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.RudinSeq
variable (Q : RudinSeq E)

theorem Erdos910.Rudin.RudinSeq.I_subset_of_forall_link {C : Set E} (hC : IsClosed C)
    (h : ∀ N, ∃ n ≥ N, ∀ i < (Q.Γ n).len, (C ∩ (Q.Γ n).link i).Nonempty) : Q.I ⊆ C := by sorry
