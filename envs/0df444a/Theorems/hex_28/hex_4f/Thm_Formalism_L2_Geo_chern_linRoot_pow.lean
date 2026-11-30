-- Prove2me | Theorems.hex_28.hex_4f.Thm_Formalism_L2_Geo_chern_linRoot_pow
-- name    : Formalism.L2.Geo.chern_linRoot_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:19:31.122283+00:00
-- url     : https://prove2.me/theorems/284fd91d-e3bc-5cbd-9fbc-02ffe0df8ac5
-- title:
--   Geo: chern lin Root pow
-- statement:
--   The Geo construction uses the chern lin Root pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/ShimuraSheafOfIndefiniteSubspace.lean#L139-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/ShimuraSheafOfIndefiniteSubspace.lean#L139-L148

import Definitions.hex_25.hex_25.Def_Formalism_LocalToGlobal_LatticeGeometry_CompNe
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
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

theorem Formalism.L2.Geo.chern_linRoot_pow {w : Dat D Lev} (U : ShimU D G jC ng w) (hM : MumfordU U)
    (la : D.what₂.Tau → Fin w.N → ℤ) :
    U.cx.chern (Formalism.DegreeFormula.linRoot (fun τ i => (la τ i : ℝ)) ^ Formalism.DegreeFormula.dimFl D.what₂.Tau w.N) =
      ∑ c, ((G.inter (U.alg.Yv c) (fun _ => U.alg.Lw c la) : ℤ) : ℝ) := by sorry
