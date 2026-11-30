-- Prove2me | Theorems.hex_1b.hex_82.Thm_FoundationsML_MultiClass_multiclass_loss_lipschitz_constants_examples
-- name    : FoundationsML.MultiClass.multiclass_loss_lipschitz_constants_examples
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:54:39.682505+00:00
-- url     : https://prove2.me/theorems/1b82c050-3e15-509c-af82-f3f6de741787
-- title:
--   Lipschitz constants of multi-class losses (Crammer–Singer, multinomial logistic, Weston–Watkins, Lee–Lin–Wahba, Jenssen) w.r.t. $\ell_\infty$, $\ell_2$ and the $\ell_2$ variant
-- statement:
--   These are the Lipschitz properties of five standard multi-class loss functions, established by Lei, Dogan, Zhou and Kloft (Examples 1–5) to feed their structural lemma and covering-number bounds.
--
--   Let $c\ge2$ be the number of classes, $y\in\{1,\dots,c\}$ a label, and $t,t'\in\mathbb R^c$ score vectors. Write $\|t-t'\|_\infty=\max_j|t_j-t'_j|$ and $\|t-t'\|_2=(\sum_j(t_j-t'_j)^2)^{1/2}$. Let $\ell:\mathbb R\to\mathbb R$ be non-increasing and $L_\ell$-Lipschitz ($L_\ell\ge0$).
--
--   1. **Multi-class margin loss** (Crammer–Singer), $\Psi_y(t)=\max_{y'\ne y}\ell(t_y-t_{y'})$. It is $2L_\ell$-Lipschitz with respect to both $\|\cdot\|_\infty$ and $\|\cdot\|_2$, and
--   $$
--   \Psi_y(t)=\ell\Big(t_y-\max_{y'\ne y}t_{y'}\Big),
--   $$
--   so $\Psi_y(h(x))=\ell(\rho_h(x,y))$ for the multi-class margin $\rho_h$.
--   2. **Multinomial logistic loss**, $\Psi^m_y(t)=\log\sum_{j=1}^ce^{t_j-t_y}$. It is $2$-Lipschitz with respect to $\|\cdot\|_\infty$ and $\|\cdot\|_2$.
--   3. **Weston–Watkins loss**, $\tilde\Psi_y(t)=\sum_{j=1}^c\ell(t_y-t_j)$. It satisfies
--   $$
--   |\tilde\Psi_y(t)-\tilde\Psi_y(t')|\le L_\ell\sqrt c\,\|t-t'\|_2+L_\ell c\,|t_y-t'_y| ,
--   $$
--   that is, Lipschitz with respect to the variant of the $\ell_2$-norm with constant pair $(L_\ell\sqrt c,L_\ell c)$ and index $y$. It is also $2L_\ell c$-Lipschitz with respect to $\|\cdot\|_\infty$.
--   4. **Constrained-comparison loss** (Lee–Lin–Wahba), $\bar\Psi_y(t)=\sum_{j\ne y}\ell(-t_j)$. It is $L_\ell\sqrt c$-Lipschitz with respect to $\|\cdot\|_2$ and $L_\ell c$-Lipschitz with respect to $\|\cdot\|_\infty$.
--   5. **Loss of Jenssen et al.**, $\hat\Psi_y(t)=\ell(t_y)$. It is Lipschitz with respect to the variant of the $\ell_2$-norm with constant pair $(0,L_\ell)$ and index $y$, and $L_\ell$-Lipschitz with respect to $\|\cdot\|_\infty$.
--
--   Combined with the structural lemma for Gaussian complexities, these constants give the class-size dependence of the generalization bounds for the corresponding multi-class SVMs.
--
--   **Formalization Note** The paper states Examples 4 and 5 on the hyperplane $\sum_jt_j=0$; the inequalities hold for all $t,t'\in\mathbb R^c$, which is what is proved. Monotonicity of $\ell$ is used only for the identity in item 1. The maximum over $y'\ne y$ is `Finset.sup'` over `univ.erase y`.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.1, Examples 1-5 (eqs. (22)-(27)), pp. 13-14; proofs in Section 6.4, pp. 34-35

import Mathlib

namespace FoundationsML.MultiClass

open Finset
theorem multiclass_loss_lipschitz_constants_examples (c : ℕ) (hc : 2 ≤ c) (y : Fin c) (ℓ : ℝ → ℝ) (Lℓ : ℝ) (hLℓ : 0 ≤ Lℓ)
    (hanti : Antitone ℓ) (hlip : ∀ a b, |ℓ a - ℓ b| ≤ Lℓ * |a - b|) :
    haveI : NeZero c := ⟨by omega⟩
    let ninf : (Fin c → ℝ) → (Fin c → ℝ) → ℝ :=
      fun t t' => univ.sup' univ_nonempty (fun j => |t j - t' j|)
    let n2 : (Fin c → ℝ) → (Fin c → ℝ) → ℝ := fun t t' => Real.sqrt (∑ j, (t j - t' j) ^ 2)
    ∀ hne : (univ.erase y).Nonempty,
    -- Example 1: Ψ(t) = max_{y' ≠ y} ℓ(t_y - t_{y'})
    ((∀ t t' : Fin c → ℝ, |(univ.erase y).sup' hne (fun j => ℓ (t y - t j)) -
          (univ.erase y).sup' hne (fun j => ℓ (t' y - t' j))| ≤ 2 * Lℓ * ninf t t') ∧
      (∀ t t' : Fin c → ℝ, |(univ.erase y).sup' hne (fun j => ℓ (t y - t j)) -
          (univ.erase y).sup' hne (fun j => ℓ (t' y - t' j))| ≤ 2 * Lℓ * n2 t t') ∧
      (∀ t : Fin c → ℝ, (univ.erase y).sup' hne (fun j => ℓ (t y - t j)) =
          ℓ (t y - (univ.erase y).sup' hne t))) ∧
    -- Example 2: multinomial logistic loss
    ((∀ t t' : Fin c → ℝ, |Real.log (∑ j, Real.exp (t j - t y)) - Real.log (∑ j, Real.exp (t' j - t' y))| ≤
          2 * ninf t t') ∧
      (∀ t t' : Fin c → ℝ, |Real.log (∑ j, Real.exp (t j - t y)) - Real.log (∑ j, Real.exp (t' j - t' y))| ≤
          2 * n2 t t')) ∧
    -- Example 3: Weston–Watkins loss ∑_j ℓ(t_y - t_j)
    ((∀ t t' : Fin c → ℝ, |∑ j, ℓ (t y - t j) - ∑ j, ℓ (t' y - t' j)| ≤
          Lℓ * Real.sqrt c * n2 t t' + Lℓ * c * |t y - t' y|) ∧
      (∀ t t' : Fin c → ℝ, |∑ j, ℓ (t y - t j) - ∑ j, ℓ (t' y - t' j)| ≤ 2 * Lℓ * c * ninf t t')) ∧
    -- Example 4: ∑_{j ≠ y} ℓ(-t_j)
    ((∀ t t' : Fin c → ℝ, |∑ j ∈ univ.erase y, ℓ (-t j) - ∑ j ∈ univ.erase y, ℓ (-t' j)| ≤
          Lℓ * Real.sqrt c * n2 t t') ∧
      (∀ t t' : Fin c → ℝ, |∑ j ∈ univ.erase y, ℓ (-t j) - ∑ j ∈ univ.erase y, ℓ (-t' j)| ≤
          Lℓ * c * ninf t t')) ∧
    -- Example 5: ℓ(t_y)
    ((∀ t t' : Fin c → ℝ, |ℓ (t y) - ℓ (t' y)| ≤ 0 * n2 t t' + Lℓ * |t y - t' y|) ∧
      (∀ t t' : Fin c → ℝ, |ℓ (t y) - ℓ (t' y)| ≤ Lℓ * ninf t t')) := by sorry

end FoundationsML.MultiClass
