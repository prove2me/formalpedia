-- Prove2me | Theorems.hex_19.hex_2d.Thm_LPCA_vertexSummandPersistence
-- name    : LPCA.vertexSummandPersistence
-- status  : Proved
-- author  : @kaiyue
-- created : 2026-12-15T00:58:10.949188+00:00
-- url     : https://prove2.me/theorems/192d804f-6307-5eb8-911d-db1a9e89a4ac
-- title:
--   Theorem 3.4(a) — multidegreewise summand decomposition of vertex-prime local-cohomology persistence
-- statement:
--   Let $\Bbbk$ be a field, $V$ a finite vertex set with an injective labelling $\mathrm{rank}\colon V\hookrightarrow\mathbb N$ (used only to fix Čech and simplicial signs), $\Delta$ a finite downward-closed family of subsets of $V$ (the void complex, $\{\varnothing\}$ and ghost vertices are allowed), and $f$ a real face weight with $f(\tau)\le f(\sigma)$ whenever $\tau\subseteq\sigma\in\Delta$. Put $\Delta^t=\{\sigma\in\Delta: f(\sigma)\le t\}$. Fix $i\in V$, $q\in\mathbb N$, and write $S'=\Bbbk[x_v:v\ne i]$, $\mathfrak p_i=(x_v:v\neq i)$, $\mathfrak m'$ the irrelevant ideal of $S'$. A multidegree is written $\alpha=(c;b)$ with $c\in\mathbb Z$ the $x_i$-exponent and $b\in\mathbb Z^{V\setminus\{i\}}$; $\operatorname{supp}_\pm(b)$ are the sets of coordinates where $b$ is positive/negative. $\mathbb V^q_{i,\alpha}$ is the $\mathbb R^{\mathrm{op}}$-indexed persistence module $t\mapsto H^q_{\mathfrak p_i}(\Bbbk[\Delta^t])_\alpha$ (the actual degree-$\alpha$ subspace of Mathlib's Ext-colimit local cohomology), with the map from level $t$ to level $s\le t$ induced by the surjection $\Bbbk[\Delta^t]\to\Bbbk[\Delta^s]$. $\mathbb D^q_{i,b}$ and $\mathbb L^q_{i,b}$ are the $\mathbb R^{\mathrm{op}}$-indexed modules $t\mapsto H^q_{\mathfrak m'}(\Bbbk[\operatorname{del}_{\Delta^t}(i)])_b$ and $t\mapsto H^q_{\mathfrak m'}(\Bbbk[\operatorname{link}_{\Delta^t}(i)])_b$, the complexes regarded on the vertex set $V\setminus\{i\}$, with maps induced by the deletion/link surjections. Then, as $\mathbb R^{\mathrm{op}}$-indexed persistence modules (natural isomorphisms of functors, including all structure maps):
--
--   1. if $c=0$, $\mathbb V^q_{i,(c;b)}\cong\mathbb D^q_{i,b}$;
--   2. if $c\ge 1$, $\mathbb V^q_{i,(c;b)}\cong\mathbb L^q_{i,b}$;
--   3. if $c\le -1$, $\mathbb V^q_{i,(c;b)}=0$ (a zero object of the functor category);
--   4. in particular, for $c,c'\ge1$, $\mathbb V^q_{i,(c;b)}\cong\mathbb V^q_{i,(c';b)}$.
--
--   The Lean statement asserts only that such isomorphisms exist (`Nonempty`); the paper's word 'canonically' is not formalized. Part (b) of Theorem 3.4 (graded module-valued naturality) is not part of this statement.
-- source:
--   https://arxiv.org/abs/2609.02858v1, §3.1, Theorem 3.4(a) (Kaiyue He, Faisal Suwayyid, Guo-Wei Wei, Localized Persistent Commutative Algebra)

import Definitions.hex_b4.hex_45.Def_LPCA_Solutions_LPCA_VertexPiecePersistence_MinusOne20261025_Defs
import Definitions.hex_c2.hex_65.Def_LPCA_Solutions_LPCA_VertexSupportPieces_SixTwo20261211_Defs
import Definitions.hex_45.hex_48.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_MinusOne20261025_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem LPCA.vertexSummandPersistence (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (q : ℕ) (c : ℤ) (b : {v : V // v ≠ i} → ℤ) :
    (c = 0 →
      Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q ≅
        vertexDeletionPiecePersistence k rank K f hf i b q)) ∧
    (1 ≤ c →
      Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q ≅
        vertexLinkPiecePersistence k rank K f hf i b q)) ∧
    (c ≤ -1 →
      Limits.IsZero (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
        (extendVertexDegree i c b) q)) ∧
    (∀ c' : ℤ, 1 ≤ c → 1 ≤ c' →
      Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q ≅
        supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c' b) q)) := by sorry
