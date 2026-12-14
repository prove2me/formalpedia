-- Prove2me | Theorems.hex_0e.hex_ca.Thm_OAI_AlgebraicGeometry_ZilberPink_Effective_computable_optimal_listing
-- name    : OAI.AlgebraicGeometry.ZilberPink.Effective.computable_optimal_listing
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T22:16:56.464476+00:00
-- url     : https://prove2.me/theorems/0eca857f-a5f6-5007-af8b-03f50c8f741e
-- title:
--   Theorem 1.2 — computable listing of the optima with their defects and special closures
-- statement:
--   OpenAI, p. 2: “**Theorem 1.2.** *Fix a connected mixed Shimura variety $S$ at congruence level with a locally closed projective embedding over $\overline{\mathbb{Q}}$ on its canonical model. Let $X \subseteq S$ be locally closed, possibly reducible, given by a finite Boolean combination of polynomial equations over a number field. One can list all its complex optima, their defects and their special closures, giving the varieties over $\overline{\mathbb{Q}}$.*”
--
--   The statement. Let $S$ be a connected `Variety` with a `Form` (a model over $\overline{\mathbb{Q}}$) and `special` a predicate on subsets with `CanonicalModel S special`: $S$ is a Zariski-open and closed union of components of a space of a mixed Shimura system, embedded algebraically for its canonical models over $\overline{\mathbb{Q}}$, and `special` consists of the preimages of its special subvarieties. The conclusion is a conjunction. First, `SpecialSpec special`. Second, for every $n$ and every `ProjectiveImmersion` $j : S \to \mathbb{P}^{n-1}(\mathbb{C})$ that is `OverAlgebraicNumbers` there is a computable function $f$ from `FormulaCode`s to `ListCode`s such that for every code $p$, putting $X = j^{-1}(\mathrm{decode}\ p)$: if $X$ is Zariski-locally closed, then the decoded list $f(p)$ has no repetitions, and a triple $t$ lies in it exactly when there is a set $Z$ with `Optimal special X Z` and $t = (j(Z), \mathrm{defect}(Z), j(\mathrm{specialClosure}\ Z))$. A `FormulaCode` is a list of conjunctions of polynomial equations and inequations whose coefficients are coded algebraic numbers; `decode` reads it as the set of points of projective space it cuts out (the bundle's note describes the codes).
--
--   *Formalization note.* The paper's algorithm takes a finite record of the canonical periods as fixed input (its Section 6.3); the Lean statement asserts, for each fixed $S$, special family and embedding $j$, the existence of a computable $f$, which is how “one can list” is read for a fixed variety. “Over a number field” is read as coefficients among the coded algebraic numbers (complex algebraic numbers), which includes every number field. “Giving the varieties over $\overline{\mathbb{Q}}$” is read as: each optimum's image, and the image of its special closure, is given by a code for a Boolean combination of equations with algebraic coefficients, and the defect by a natural number. The paper's Proposition 17.1 describes each output by the Chow form of its projective closure together with the locally closed ambient set; the Lean output is the decoded set itself. As in Theorem 1.1, `CanonicalModel` is OpenAI's transcription of Pink's mixed Shimura variety with its canonical model over $\overline{\mathbb{Q}}$ (the Hecke maps and the maps from tori are algebraic for the models); this mission has not checked it against Pink's text and has not exhibited a variety that satisfies it. “At congruence level” is read through the level $K$ of the datum in `CanonicalModel`, which may be any compact open subgroup. The code of an algebraic number decodes to $0$ when its data do not isolate exactly one real root.
-- source:
--   OpenAI, Effective Zilber–Pink for mixed Shimura varieties, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf, p. 2, Theorem 1.2; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveZilberPink.lean (result family 383), Apache License 2.0

import Definitions.hex_7f.hex_59.Def_EffectiveZilberPink
import Mathlib.Computability.Partrec

namespace OAI.AlgebraicGeometry.ZilberPink.Effective

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Analytic Groups Modularity Matrix
open Pink (QGrp Hodge SDel iDel cc)

theorem computable_optimal_listing (S : Type) [Variety S] [Form S] [ConnectedSpace S]
    (special : Set S → Prop) (h : CanonicalModel S special) :
    SpecialSpec special ∧
      ∀ {n : ℕ} (j : S → CP (Fin n)), ProjectiveImmersion j → OverAlgebraicNumbers j →
        ∃ f : FormulaCode → ListCode, Computable f ∧
          ∀ p : FormulaCode,
            let X := j ⁻¹' decode n p
            let output := decodeList n (f p)
            ZLC X → output.Nodup ∧
              ∀ t, t ∈ output ↔
                ∃ Z, Optimal special X Z ∧
                  t = (j '' Z, defect special Z, j '' (specialClosure special Z)) := by
  sorry

end OAI.AlgebraicGeometry.ZilberPink.Effective
