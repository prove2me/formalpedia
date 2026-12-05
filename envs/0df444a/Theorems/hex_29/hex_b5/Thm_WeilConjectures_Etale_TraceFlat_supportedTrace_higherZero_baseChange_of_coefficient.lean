-- Prove2me | Theorems.hex_29.hex_b5.Thm_WeilConjectures_Etale_TraceFlat_supportedTrace_higherZero_baseChange_of_coefficient
-- name    : WeilConjectures.Etale.TraceFlat.supportedTrace_higherZero_baseChange_of_coefficient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:54.018431+00:00
-- url     : https://prove2.me/theorems/29b57dd4-ac8d-5cd0-89a3-960284944ac1
-- title:
--   The supported trace commutes with base change, through $R^0p_*$
-- statement:
--   In the setting of the previous statement (universe $0$), the same compatibility holds with $p_*$ replaced by $R^0p_*$ and the base change morphism for $R^0$: $v^{*}$ of ($R^0p_*\cong p_*$ followed by the supported trace) equals the base change morphism, followed by $R^0p'_*c$, $R^0p'_*\cong p'_*$ and the supported trace of $(j',p')$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for the sheaves and maps named here; they are expanded in this text.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Mathlib
import Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
local notation "PB" => smallEtalePullback
variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
  {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hP : IsPullback i p' p v)
  [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
  [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
  (F : SmallEtaleAbelianSheaf Y)
local notation "D" => (Functor.obj (PB (j ≫ p) ⋙ shriek j) F)
local notation "D'" => (Functor.obj (PB (j' ≫ p') ⋙ shriek j') (Functor.obj (PB v) F))
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.supportedTrace_higherZero_baseChange_of_coefficient
    (c : (PB i).obj D ⟶ D')
    (hforget : (PB i).map ((forgetSupport j p).app F) ≫ (sqPullIso p v p' i hP.w.symm).hom.app F =
      c ≫ (forgetSupport j' p').app ((PB v).obj F)) :
    (PB v).map ((higherDirectImageZeroIso p).hom.app D ≫ (supportedTrace j p).app F) =
      higherDirectImageBaseChange hP 0 D ≫
        (higherDirectImage p' 0).map c ≫ (higherDirectImageZeroIso p').hom.app D' ≫
        (supportedTrace j' p').app ((PB v).obj F) := by sorry
