-- Prove2me | Theorems.hex_15.hex_1c.Thm_RobustTechReg_augmented_filtration
-- name    : RobustTechReg.augmented_filtration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:11:54.89702+00:00
-- url     : https://prove2.me/theorems/151cedb9-1272-50a3-b243-e7435cc02d5f
-- title:
--   Usual augmentation of a right-continuous filtration
-- statement:
--   **Usual augmentation of a right-continuous filtration.**
--
--   Let $(\Omega,\mathcal A,P)$ be a measure space, let $L\subset\mathbb R$ be a technology (level) space, and let $F=(F_l)_{l\in L}$ be a filtration indexed by levels which is right-continuous in the sense that
--   $$\bigcap_{\varepsilon>0}\ \bigvee_{l\le l'<l+\varepsilon} F_{l'}\ \subseteq\ F_l\qquad (l\in L).$$
--   Let $\bar{\mathcal A}^P$ be the $P$-completion of $\mathcal A$. Then there is a filtration $\bar F=(\bar F_l)_{l\in L}$ of sub-$\sigma$-algebras of $\bar{\mathcal A}^P$ such that
--
--   1. $A\in\bar F_l$ if and only if $A$ coincides $P$-almost surely with some $B\in F_l$ (so $\bar F_l=F_l\vee\mathcal N_P$);
--   2. every $P$-null set belongs to every $\bar F_l$ (the filtration is complete);
--   3. $\bar F$ is again right-continuous.
--
--   In other words, augmenting a right-continuous filtration by the null sets yields a filtration satisfying the *usual conditions*. This is the standard device behind the paper's treatment of stopping levels "up to null sets": e.g. in the proof of Lemma 6 an almost-sure limit of stopping levels "is still a stopping level because $(G_l)_l$ is a right-continuous filtration", and in the proof of Corollary 1 the first level after $\bar\ell$ at which the option value becomes finite is a stopping level by the début theorem, which requires the usual conditions.
--
--   **Formalization Note** The completed space is Mathlib's type synonym `NullMeasurableSpace Ω P`; right-continuity is the platform's `RobustTechReg.IsRightContinuous`.
-- source:
--   Koh & Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2: Section 3 (right-continuous filtration G, p. 9); Appendix, proof of Lemma 6 (p. 85, 'still a stopping level because (G_l)_l is a right-continuous filtration'); proof of Corollary 1 (p. 58, stopping levels up to null sets).

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace RobustTechReg
theorem augmented_filtration {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (F : Filtration L.Lvl ‹MeasurableSpace Ω›) (hF : IsRightContinuous F) (P : Measure Ω) :
    ∃ G : Filtration L.Lvl (NullMeasurableSpace.instMeasurableSpace (μ := P)),
      (∀ (l : L.Lvl) (A : Set Ω),
        MeasurableSet[G l] A ↔ ∃ B : Set Ω, MeasurableSet[F l] B ∧ A =ᵐ[P] B) ∧
      (∀ (l : L.Lvl) (A : Set Ω), P A = 0 → MeasurableSet[G l] A) ∧
      IsRightContinuous G := by sorry
end RobustTechReg
