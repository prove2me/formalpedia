-- Prove2me | Theorems.hex_0f.hex_4b.Thm_Formalism_L2_Pj_isCombAt_empty
-- name    : Formalism.L2.Pj.isCombAt_empty
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:37:33.362658+00:00
-- url     : https://prove2.me/theorems/0f4b6c2e-c415-51cd-a911-e3adbebad62a
-- title:
--   Pj: is Comb At empty
-- statement:
--   The Pj construction uses the is Comb At empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FibreUniformisationLevelTwo.lean#L239-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FibreUniformisationLevelTwo.lean#L239-L244

import Definitions.hex_df.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifLeaves
import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem Formalism.L2.Pj.isCombAt_empty {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X}
    {v : Fin 0 → (Sp (DualNumber S) ⟶ Xo.univ.t.G.left)} {cf : Fin 0 → S}
    {w : Sp (DualNumber S) ⟶ Xo.univ.t.G.left} (h : IsCombAt x v cf w) : w = (1 : tEps x ⟶ Xo.univ.t.G).left := by sorry
