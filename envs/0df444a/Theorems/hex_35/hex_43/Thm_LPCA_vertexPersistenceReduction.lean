-- Prove2me | Theorems.hex_35.hex_43.Thm_LPCA_vertexPersistenceReduction
-- name    : LPCA.vertexPersistenceReduction
-- status  : Proved
-- author  : @kaiyue
-- created : 2026-12-15T00:59:28.16874+00:00
-- url     : https://prove2.me/theorems/35436b5a-2d46-5081-851d-a42650cc9b38
-- title:
--   Proposition 3.6 — reduction of vertex-prime local-cohomology persistence to finitely many face-indexed modules
-- statement:
--   Let $\Bbbk$ be a field, $V$ a finite vertex set with an injective labelling $\mathrm{rank}\colon V\hookrightarrow\mathbb N$ (used only to fix Čech and simplicial signs), $\Delta$ a finite downward-closed family of subsets of $V$ (the void complex, $\{\varnothing\}$ and ghost vertices are allowed), and $f$ a real face weight with $f(\tau)\le f(\sigma)$ whenever $\tau\subseteq\sigma\in\Delta$. Put $\Delta^t=\{\sigma\in\Delta: f(\sigma)\le t\}$. Fix $i\in V$, $q\in\mathbb N$, and write $S'=\Bbbk[x_v:v\ne i]$, $\mathfrak p_i=(x_v:v\neq i)$, $\mathfrak m'$ the irrelevant ideal of $S'$. A multidegree is written $\alpha=(c;b)$ with $c\in\mathbb Z$ the $x_i$-exponent and $b\in\mathbb Z^{V\setminus\{i\}}$; $\operatorname{supp}_\pm(b)$ are the sets of coordinates where $b$ is positive/negative. $\mathbb V^q_{i,\alpha}$ is the $\mathbb R^{\mathrm{op}}$-indexed persistence module $t\mapsto H^q_{\mathfrak p_i}(\Bbbk[\Delta^t])_\alpha$ (the actual degree-$\alpha$ subspace of Mathlib's Ext-colimit local cohomology), with the map from level $t$ to level $s\le t$ induced by the surjection $\Bbbk[\Delta^t]\to\Bbbk[\Delta^s]$. $\mathbb D^q_{i,b}$ and $\mathbb L^q_{i,b}$ are the $\mathbb R^{\mathrm{op}}$-indexed modules $t\mapsto H^q_{\mathfrak m'}(\Bbbk[\operatorname{del}_{\Delta^t}(i)])_b$ and $t\mapsto H^q_{\mathfrak m'}(\Bbbk[\operatorname{link}_{\Delta^t}(i)])_b$, the complexes regarded on the vertex set $V\setminus\{i\}$, with maps induced by the deletion/link surjections. Write $\sigma=\operatorname{supp}_-(b)$ (viewed in $V$), $d=q-|\sigma|-1$, and $\Gamma^t=\operatorname{del}_{\Delta^t}(i)$ if $c=0$, $\Gamma^t=\operatorname{link}_{\Delta^t}(i)$ if $c\ge1$. Then:
--
--   **(a) Support and finiteness.** If $c\le-1$ or $\operatorname{supp}_+(b)\ne\varnothing$, then $\mathbb V^q_{i,(c;b)}=0$. Otherwise, for every $t\in\mathbb R$,
--   $$H^q_{\mathfrak p_i}(\Bbbk[\Delta^t])_{(c;b)}\cong H^q_{\mathfrak m'}(\Bbbk[\Gamma^t])_b\cong\widetilde H^{d}(\operatorname{link}_{\Gamma^t}(\sigma);\Bbbk),$$
--   this space is finite-dimensional, and it is zero whenever $\sigma\notin\Gamma^t$.
--
--   **(b) Constancy.** If $\operatorname{supp}_+(b)=\operatorname{supp}_+(b')=\varnothing$, $\operatorname{supp}_-(b)=\operatorname{supp}_-(b')$, and either $c=c'=0$ or $c,c'\ge1$, then $\mathbb V^q_{i,(c;b)}\cong\mathbb V^q_{i,(c';b')}$ as persistence modules. In particular, when $\operatorname{supp}_+(b)=\varnothing$, $\mathbb V^q_{i,(c;b)}\cong\mathbb V^q_{i,(0;-\mathbf 1_\sigma)}$ if $c=0$ and $\mathbb V^q_{i,(c;b)}\cong\mathbb V^q_{i,(1;-\mathbf 1_\sigma)}$ if $c\ge1$.
--
--   **(c) Finite family.** For every $(c;b)$, either $\mathbb V^q_{i,(c;b)}=0$, or $\mathbb V^q_{i,(c;b)}\cong\mathbb V^q_{i,(0;-\mathbf 1_\tau)}$ for some $\tau\in\operatorname{del}_\Delta(i)$, or $\mathbb V^q_{i,(c;b)}\cong\mathbb V^q_{i,(1;-\mathbf 1_\tau)}$ for some $\tau\in\operatorname{link}_\Delta(i)$; every $\mathbb V^q_{i,\alpha}$ is pointwise finite-dimensional. Moreover, for each $t$, if $\widetilde H^{q-|\tau|-1}(\operatorname{link}_{\operatorname{link}_{\Delta^t}(i)}(\tau);\Bbbk)\ne0$ for some $\tau\subseteq V\setminus\{i\}$ (a nonzero link term), or $\widetilde H^{q-|\tau|-1}(\operatorname{link}_{\operatorname{del}_{\Delta^t}(i)}(\tau);\Bbbk)\ne0$ for some nonempty $\tau\subseteq V\setminus\{i\}$, then the external direct sum $\bigoplus_{\alpha\in\mathbb Z^V}H^q_{\mathfrak p_i}(\Bbbk[\Delta^t])_\alpha$ is infinite-dimensional; so the total sum is not pointwise finite-dimensional.
--
--   The middle term $H^q_{\mathfrak m'}(\Bbbk[\Gamma^t])_b$ is over the vertex set $V\setminus\{i\}$; the link complexes in the last term and in (c) are on $V$. Void links have zero reduced cohomology.
-- source:
--   https://arxiv.org/abs/2609.02858v1, §3.2, Proposition 3.6 (Kaiyue He, Faisal Suwayyid, Guo-Wei Wei, Localized Persistent Commutative Algebra)

import Definitions.hex_d0.hex_4b.Def_LPCA_Solutions_LPCA_VertexHochsterPersistence_MinusOne20261025_Defs
import Definitions.hex_c2.hex_65.Def_LPCA_Solutions_LPCA_VertexSupportPieces_SixTwo20261211_Defs
import Definitions.hex_d8.hex_71.Def_LPCA_Solutions_LPCA_SupportCohomologyPieces_SixTwo20261211_Defs
import Definitions.hex_c4.hex_29.Def_LPCA_Solutions_LPCA_FiniteCochainHomology_CriticalModel20261025_Defs
import Definitions.hex_55.hex_e6.Def_LPCA_Solutions_LPCA_SimplexContraction_Defs
import Definitions.hex_97.hex_ea.Def_LPCA_Proofs_BassLyubeznik_SignedCore_hc_inc_sum_Defs
import Definitions.hex_04.hex_4f.Def_LPCA_Solutions_LPCA_AmbientHochsterRanks_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem LPCA.vertexPersistenceReduction (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f) (i : V) (q : ℕ) :
    -- (a) support: vanishing for `c ≤ -1` or `supp₊(b) ≠ ∅`
    (∀ (c : ℤ) (b : {v : V // v ≠ i} → ℤ), (c ≤ -1 ∨ positiveSupport b ≠ ∅) →
      Limits.IsZero (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
        (extendVertexDegree i c b) q)) ∧
    -- (a) finiteness and Hochster identification, `c = 0` (`Γᵗ = del_{Δᵗ}(i)`)
    (∀ (c : ℤ) (b : {v : V // v ≠ i} → ℤ), c = 0 → positiveSupport b = ∅ → ∀ t : ℝ,
      Nonempty ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t) ≅
        ModuleCat.of k (supportCohomologyPiece k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion (level K f hf t) i) (complementEmbedding i))
          Finset.univ b q)) ∧
      Nonempty ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t) ≅
        reducedFaceCohomology k rank
          (link (deletion (level K f hf t) i) ((negativeSupport b).map (complementEmbedding i)))
          ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)) ∧
      FiniteDimensional k ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t)) ∧
      ((negativeSupport b).map (complementEmbedding i) ∉ (deletion (level K f hf t) i).faces →
        Limits.IsZero ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t)))) ∧
    -- (a) finiteness and Hochster identification, `c ≥ 1` (`Γᵗ = link_{Δᵗ}(i)`)
    (∀ (c : ℤ) (b : {v : V // v ≠ i} → ℤ), 1 ≤ c → positiveSupport b = ∅ → ∀ t : ℝ,
      Nonempty ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t) ≅
        ModuleCat.of k (supportCohomologyPiece k ((complementEmbedding i).trans rank)
          (restrictComplex (link (level K f hf t) {i}) (complementEmbedding i))
          Finset.univ b q)) ∧
      Nonempty ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t) ≅
        reducedFaceCohomology k rank
          (link (link (level K f hf t) {i}) ((negativeSupport b).map (complementEmbedding i)))
          ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)) ∧
      FiniteDimensional k ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t)) ∧
      ((negativeSupport b).map (complementEmbedding i) ∉ (link (level K f hf t) {i}).faces →
        Limits.IsZero ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t)))) ∧
    -- (b) constancy: dependence on `b` only through `σ = supp₋(b)`, and on `c ≥ 1` not at all
    (∀ (c c' : ℤ) (b b' : {v : V // v ≠ i} → ℤ),
      positiveSupport b = ∅ → positiveSupport b' = ∅ → negativeSupport b = negativeSupport b' →
      ((c = 0 ∧ c' = 0) ∨ (1 ≤ c ∧ 1 ≤ c')) →
      Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q ≅
        supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c' b') q)) ∧
    -- (b) the squarefree representatives `b = -1_σ`, and `c = 1` for `c ≥ 1`
    (∀ (c : ℤ) (b : {v : V // v ≠ i} → ℤ), positiveSupport b = ∅ →
      (c = 0 →
        Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i c b) q ≅
          supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i 0 (squarefreeNegativeDegree (negativeSupport b))) q)) ∧
      (1 ≤ c →
        Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i c b) q ≅
          supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i 1 (squarefreeNegativeDegree (negativeSupport b))) q))) ∧
    -- (c) reduction to the finite face-indexed collection
    (∀ (c : ℤ) (b : {v : V // v ≠ i} → ℤ),
      Limits.IsZero (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
        (extendVertexDegree i c b) q) ∨
      (∃ σ : Finset {v : V // v ≠ i}, σ.map (complementEmbedding i) ∈ (deletion K i).faces ∧
        Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i c b) q ≅
          supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i 0 (squarefreeNegativeDegree σ)) q)) ∨
      (∃ σ : Finset {v : V // v ≠ i}, σ.map (complementEmbedding i) ∈ (link K {i}).faces ∧
        Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i c b) q ≅
          supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i 1 (squarefreeNegativeDegree σ)) q))) ∧
    -- (c) every member is pointwise finite-dimensional
    (∀ (α : V → ℤ) (t : ℝ),
      FiniteDimensional k ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
        α q).obj (OrderDual.toDual t))) ∧
    -- (c) the total sum over all multidegrees is not pointwise finite-dimensional
    (∀ t : ℝ,
      ((∃ σ : Finset {v : V // v ≠ i}, ¬ Limits.IsZero (reducedFaceCohomology k rank
          (link (link (level K f hf t) {i}) (σ.map (complementEmbedding i)))
          ((q : ℤ) - (σ.card : ℤ) - 1))) ∨
        (∃ σ : Finset {v : V // v ≠ i}, σ.Nonempty ∧ ¬ Limits.IsZero (reducedFaceCohomology k rank
          (link (deletion (level K f hf t) i) (σ.map (complementEmbedding i)))
          ((q : ℤ) - (σ.card : ℤ) - 1)))) →
      ¬ FiniteDimensional k (DirectSum (V → ℤ)
        (fun α => supportCohomologyPiece k rank (level K f hf t) (vertexSupport i) α q))) := by sorry
