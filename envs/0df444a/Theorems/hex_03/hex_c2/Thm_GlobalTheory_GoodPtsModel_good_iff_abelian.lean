-- Prove2me | Theorems.hex_03.hex_c2.Thm_GlobalTheory_GoodPtsModel_good_iff_abelian
-- name    : GlobalTheory.GoodPtsModel.good_iff_abelian
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:39:46.724+00:00
-- url     : https://prove2.me/theorems/03c2f1d2-6dcb-562d-910c-2e6db9694b5b
-- title:
--   Good Pts Model: good iff abelian
-- statement:
--   The Good Pts Model construction uses the good iff abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/BddGoodOfBddAll.lean#L166-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/BddGoodOfBddAll.lean#L166-L176

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_56.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGoodOfBddAll
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodPtsModel
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable {la : HeightOneSpectrum (𝓞 c.F)}

theorem GlobalTheory.GoodPtsModel.good_iff_abelian {T : CDVR} {io : c.F →+* T.Fr} (y : IntFr Xo c T io) :
    Good y ↔ ∃ (G : SAB H (Sp T.V)) (t' : SAB H (Sp T.Fr))
      (_ : SABMap t' Xo.univ.t (letI := io.toAlgebra; y.1.x))
      (_ : SABMap t' G (spMap (algebraMap T.V T.Fr))), IsAbelianScheme G.G := by sorry
