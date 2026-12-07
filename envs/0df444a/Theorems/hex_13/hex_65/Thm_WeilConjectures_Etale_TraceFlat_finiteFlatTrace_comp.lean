-- Prove2me | Theorems.hex_13.hex_65.Thm_WeilConjectures_Etale_TraceFlat_finiteFlatTrace_comp
-- name    : WeilConjectures.Etale.TraceFlat.finiteFlatTrace_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:21.760333+00:00
-- url     : https://prove2.me/theorems/136514a0-bd26-5f8d-99ff-2ac50b1b5a68
-- title:
--   The trace of a composite of finite flat morphisms is the composite of traces
-- statement:
--   For $f:X\to Y$ and $g:Y\to Z$ finite, flat and of finite presentation (universe $0$) and every abelian sheaf $F$ on $Z_{ét}$, $\mathrm{Tr}_{g\circ f}=\mathrm{Tr}_g\circ g_*(\mathrm{Tr}_f)$ after the comparison $(g\circ f)_*(g\circ f)^{*}F\cong g_*f_*f^{*}g^{*}F$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for pullback and pushforward; they are expanded in this text.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Théorème 6.2.3: trace morphism $\mathrm{Tr}_f:f_!f^*F\to F$ for quasi-finite separated flat morphisms of finite presentation, functorial, compatible with base change and composition, p. 270 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_e4.hex_d4.Def_WeilConjectures_Etale_TraceFlatClopenRankHeavy
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_48.hex_e8.Def_WeilConjectures_Etale_TraceFlatSiteRankHeavy
import Mathlib
import Definitions.hex_4f.hex_26.Def_WeilConjectures_Etale_TraceFlatFiniteTraceComposition

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale GrothendieckTopology
local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
open private WeilConjectures.Etale.TraceFlat.compTraceInput from Definitions.hex_4f.hex_26.Def_WeilConjectures_Etale_TraceFlatFiniteTraceComposition
open private compTraceInput from Definitions.hex_4f.hex_26.Def_WeilConjectures_Etale_TraceFlatFiniteTraceComposition
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
  [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.finiteFlatTrace_comp (F : SmallEtaleAbelianSheaf Z) :
    (finiteFlatTrace (f ≫ g)).hom.app F = compTraceInput f g F ≫
      (PF g).map ((finiteFlatTrace f).hom.app ((PB g).obj F)) ≫
      (finiteFlatTrace g).hom.app F := by sorry
