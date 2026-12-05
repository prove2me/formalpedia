-- Prove2me | Theorems.hex_2d.hex_cb.Thm_WeilConjectures_CurveTrace_Trace_excisionOpenComplex_shortExact
-- name    : WeilConjectures.CurveTrace.Trace.excisionOpenComplex_shortExact
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:43:25.251148+00:00
-- url     : https://prove2.me/theorems/2dcbec12-c3b2-5856-a816-9887a35b0203
-- title:
--   The excision sequence is short exact
-- statement:
--   Let $i_Z:Z\to U$ be a closed immersion and $j':U'\to U$ an open immersion onto its complement (universe $0$). For every abelian sheaf $F$ on $U_{ét}$, $0\to j'_!j'^{*}F\to F\to i_{Z*}i_Z^{*}F\to0$ is short exact.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L): the exact sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_c6.Def_WeilConjectures_CurveTrace_TraceExcision

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Trace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal CoefficientFibre
set_option backward.isDefEq.respectTransparency.types false
variable {Z U U' : Scheme.{0}} (iZ : Z ⟶ U) [IsClosedImmersion iZ] (j' : U' ⟶ U)
  [IsOpenImmersion j'] (hcompl : Set.range iZ.base = (Set.range j'.base)ᶜ)

theorem WeilConjectures.CurveTrace.Trace.excisionOpenComplex_shortExact (F : SmallEtaleAbelianSheaf U) :
    (excisionOpenComplex iZ j' hcompl F).ShortExact := by sorry
