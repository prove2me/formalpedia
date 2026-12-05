-- Prove2me | Theorems.hex_0d.hex_58.Thm_WeilConjectures_Etale_TraceFlat_exists_supported_component_sections
-- name    : WeilConjectures.Etale.TraceFlat.exists_supported_component_sections
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:15.945436+00:00
-- url     : https://prove2.me/theorems/0d5806f8-3565-5da6-87b6-feb664d850b6
-- title:
--   Stalk components of a supported section vanish off the open
-- statement:
--   Let $j:U\to P$ be an open immersion and $p:P\to Y$ finite (universe $0$); for an abelian sheaf $F$ on $Y_{ét}$ consider $j_!(p\circ j)^{*}F$ and the forget-support map $j_!(p\circ j)^{*}F\to p^{*}F$. Let $s$ be a geometric point of $Y$ with algebraically closed field, $V$ a neighbourhood and $a$ a section of $p_*j_!(p\circ j)^{*}F$ over $V$. There are a smaller neighbourhood and sections $b_t$ of $F$, one per fibre point $t$ of $p$ over $s$, whose germs are the stalk components of the image of $a$ in $p_*p^{*}F$, with $b_t=0$ when $t$ is outside $j(U)$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for the sheaves and maps named here; they are expanded in this text.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk
import Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness (germ)
variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
variable {Y : Scheme.{0}} (p : P ⟶ Y) [IsFinite p]
  {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  (F : SmallEtaleAbelianSheaf Y)
local notation "G" => Functor.obj (smallEtalePullback (j ≫ p) ⋙ shriek j) F
local notation "H" => Functor.obj (smallEtalePushforward p) (Functor.obj (smallEtalePullback p) F)
local notation "Hs" => Functor.obj (smallEtalePushforward p) G
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.exists_supported_component_sections
    (V : Y.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (a : ToType ((Hs).obj.obj (op V))) :
    let α := (smallEtalePushforward p).map ((forgetSupport j p).app F)
    ∃ (V' : Y.Etale) (x' : (Scheme.pointSmallEtale s).fiber.obj V') (g : V' ⟶ V)
      (b : FibPt p s → ToType (F.obj.obj (op V'))),
      (Scheme.pointSmallEtale s).fiber.map g x' = x ∧
      (∀ t, germ F x' (b t) =
        traceComponent p s F t (germ H x (α.hom.app (op V) a))) ∧
      ∀ t, t.val default ∉ Set.range j → b t = 0 := by sorry
