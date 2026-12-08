-- Prove2me | Theorems.hex_3b.hex_a6.Thm_FactoredSpaceModels_BayesianNetwork_DAG_perfectmap
-- name    : FactoredSpaceModels.BayesianNetwork.DAG.perfectmap
-- status  : Proved
-- author  : @holgerdell
-- created : 2026-12-08T15:08:24.814076+00:00
-- url     : https://prove2.me/theorems/3ba6e726-a87d-58db-9e7b-d764f18174d0
-- title:
--   Proposition 5.8 — Perfect maps of graphs and factored spaces
-- statement:
--   1. Let $V$ be finite, and let each value space $\mathrm{Val}(X_v)$ be finite with at least two elements. Let $P$ be a distribution on an observation space of the form $\mathrm{Obs}=\prod_{v\in V}\mathrm{Val}(X_v)$, and write $X=(X_v)_{v\in V}$. If a DAG $G$ on $V$ is a perfect map of $P$, then there is a factored space model $\mathcal M=(\Omega,X)$ that is also a perfect map of $P$ with regard to $X$.
--   2. There exists a finite family of observed variables $Y=(Y_w)_{w\in W}$ with joint distribution $Q$ such that a factored space model is a perfect map of $Q$ with regard to $Y$ and no DAG on $W$ is a perfect map of $Q$.
-- source:
--   https://arxiv.org/html/2412.02579v2#S5.Thmtheorem8

import Definitions.hex_b4.hex_cf.Def_FactoredSpaceModels_PerfectMaps

open Classical FactoredSpaceModels FactoredSpaceModels.BayesianNetwork

variable {V : Type*} [Fintype V]
variable (G : FactoredSpaceModels.BayesianNetwork.DAG V)
variable [∀ v, Fintype (G.Val v)] [∀ v, Nontrivial (G.Val v)]

theorem FactoredSpaceModels.BayesianNetwork.DAG.perfectmap (P : PMF G.valueSpace) :
    (G.IsPerfectMapOf P → G.toFactoredSpaceModel.IsPerfectMapOf P G.node) ∧
    (∃ (W : Type) (_ : Fintype W) (Val : W → Type) (_ : ∀ w, Fintype (Val w))
        (_ : ∀ w, Nontrivial (Val w)) (Q : PMF (ValProd Val))
        (I : Type) (_ : Fintype I) (M : FactoredSpaceModel.{0, 0, 0} I (ValProd Val))
        (_ : ∀ i, Fintype (M.space.Factor i)) (Y : ∀ w, M.space → Val w),
      M.IsPerfectMapOf Q Y ∧ ¬ ∃ H : DAG W, H.IsPerfectMapOn Q) := by sorry
