-- Prove2me | Theorems.hex_1d.hex_d3.Thm_Formalism_L2_Geo_shimura_sheaf_of_indefinite_subspace
-- name    : Formalism.L2.Geo.shimura_sheaf_of_indefinite_subspace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:34:55.718258+00:00
-- url     : https://prove2.me/theorems/1dd32670-ff3d-539e-99e8-8b47dee0210f
-- title:
--   Geo: shimura sheaf of indefinite subspace
-- statement:
--   The Geo construction uses the shimura sheaf of indefinite subspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/ShimuraSheafOfIndefiniteSubspace.lean#L160-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/ShimuraSheafOfIndefiniteSubspace.lean#L160-L173

import Definitions.hex_25.hex_25.Def_Formalism_LocalToGlobal_LatticeGeometry_CompNe
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Theorems.hex_d0.hex_67.Thm_Formalism_L2_Geo_datW_indef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type} {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)}
  {ng : NgPkg}

theorem Formalism.L2.Geo.shimura_sheaf_of_indefinite_subspace (X : DivX D) (levPr : X.Lev → Finset ℕ) (hlev : ∀ κ, ∀ p ∈ levPr κ, p.Prime)
    (U : ∀ w : Dat D X.Lev, ShimU D X.geo jC ng w) (hT : CompatibleLevelPrimes X levPr hlev U) (κg : X.Lev) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j < D.R.m) :
    X.shv (letI := D.host.cmStar; D.sp.W j) κg =
      toShimX (U (datW D κg j)) (datW_indef D κg h1 h2) (levPr κg) (hlev κg) := by sorry
