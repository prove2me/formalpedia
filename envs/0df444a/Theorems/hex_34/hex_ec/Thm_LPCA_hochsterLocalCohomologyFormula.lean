-- Prove2me | Theorems.hex_34.hex_ec.Thm_LPCA_hochsterLocalCohomologyFormula
-- name    : LPCA.hochsterLocalCohomologyFormula
-- status  : Proved
-- author  : @kaiyue
-- created : 2026-12-15T00:55:24.989572+00:00
-- url     : https://prove2.me/theorems/34ec3821-9706-5351-8648-de2127d55f81
-- title:
--   Theorem 2.8 — Hochster's formula for local cohomology: graded-piece dimensions and vanishing
-- statement:
--   Let $\Bbbk$ be a field, $V$ a finite vertex set with an injective labelling $\mathrm{rank}:V\hookrightarrow\mathbb N$ (fixing the vertex order, hence Čech signs and the orientation of simplicial cochains), and $\Gamma$ a finite downward-closed face family on $V$ (the void complex and ghost vertices are allowed). Let $S=\Bbbk[x_v:v\in V]$, $\mathfrak m=(x_v:v\in V)$, and $\Bbbk[\Gamma]=S/I_\Gamma$. For $q\in\mathbb N$ let $H^q_{\mathfrak m}(\Bbbk[\Gamma])$ be the local cohomology module (Mathlib's Ext-colimit definition), regarded as a $\Bbbk$-vector space, and for $a\in\mathbb Z^V$ let $H^q_{\mathfrak m}(\Bbbk[\Gamma])_a$ be its multidegree-$a$ piece. Put $\operatorname{supp}_+(a)=\{j:a_j>0\}$ and $\sigma=\operatorname{supp}_-(a)=\{j:a_j<0\}$.
--
--   1. If $\operatorname{supp}_+(a)=\varnothing$ and $\sigma\in\Gamma$, then
--   $$H^q_{\mathfrak m}(\Bbbk[\Gamma])_a\;\cong\;\widetilde H^{\,q-|\sigma|-1}\bigl(\operatorname{link}_\Gamma(\sigma);\Bbbk\bigr)\quad\text{and hence}\quad \dim_\Bbbk H^q_{\mathfrak m}(\Bbbk[\Gamma])_a=\dim_\Bbbk\widetilde H^{\,q-|\sigma|-1}\bigl(\operatorname{link}_\Gamma(\sigma);\Bbbk\bigr),$$
--   where $\operatorname{link}_\Gamma(\sigma)=\{\tau\in\Gamma:\tau\cap\sigma=\varnothing,\ \tau\cup\sigma\in\Gamma\}$ and $\widetilde H^{r}$ is reduced simplicial cohomology (with $\widetilde H^{-1}(\{\varnothing\};\Bbbk)=\Bbbk$), the degree $r=q-|\sigma|-1\in\mathbb Z$.
--   2. If $\operatorname{supp}_+(a)\neq\varnothing$ or $\sigma\notin\Gamma$, then $H^q_{\mathfrak m}(\Bbbk[\Gamma])_a=0$.
-- source:
--   https://arxiv.org/abs/2609.02858v1, §2.4 "The combinatorial (Hochster) dictionary", Theorem 2.8 (Hochster's local-cohomology formula), multidegreewise statement ('In particular ...') (Kaiyue He, Faisal Suwayyid, Guo-Wei Wei, Localized Persistent Commutative Algebra)

import Definitions.hex_65.hex_73.Def_LPCA_Solutions_LPCA_HochsterPersistence_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem LPCA.hochsterLocalCohomologyFormula (rank : V ↪ ℕ) (K : Complex V) (a : V → ℤ) (q : ℕ) :
    (positiveSupport a = ∅ → negativeSupport a ∈ K.faces →
      Nonempty (ModuleCat.of k (supportCohomologyPiece k rank K Finset.univ a q) ≅
        reducedFaceCohomology k rank (link K (negativeSupport a))
          ((q : ℤ) - ((negativeSupport a).card : ℤ) - 1)) ∧
      Module.finrank k (supportCohomologyPiece k rank K Finset.univ a q) =
        Module.finrank k (reducedFaceCohomology k rank (link K (negativeSupport a))
          ((q : ℤ) - ((negativeSupport a).card : ℤ) - 1))) ∧
    ((positiveSupport a ≠ ∅ ∨ negativeSupport a ∉ K.faces) →
      supportCohomologyPiece k rank K Finset.univ a q = ⊥) := by sorry
