-- Prove2me | Theorems.hex_03.hex_c9.Thm_Formalism_L2_Geo_FormsPkg_mulC_add_right
-- name    : Formalism.L2.Geo.FormsPkg.mulC_add_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:35:40.007483+00:00
-- url     : https://prove2.me/theorems/03c992d6-6d11-5c13-8a08-bd623f53cef2
-- title:
--   Forms Pkg: mul C add right
-- statement:
--   The Forms Pkg construction uses the mul C add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/InstAddCommSemigroupWt.lean#L359-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/InstAddCommSemigroupWt.lean#L359-L362

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_47.hex_ee.Def_Formalism_LocalToGlobal_LatticeGeometry_ArVolEqOfNef
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_a7.hex_6c.Def_Formalism_LocalToGlobal_LatticeGeometry_InstAddCommSemigroupWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
attribute [instance] FormsPkg.fKO FormsPkg.nfKO FormsPkg.acgC FormsPkg.modC FormsPkg.fdC
  FormsPkg.modOC FormsPkg.towC FormsPkg.acgF FormsPkg.modF
open Formalism.L2.Geo.FormsPkg
variable {D : D7} {G : DV.Geo D.what₂.LL} {NW : ℕ → ℕ} {CompW : ℕ → Type} [∀ j, Fintype (CompW j)]
  {algW : ∀ j, AlgPkg G D.what₂.Tau (NW j) (CompW j)} {PtY : ℕ → ℕ → Type}
  (P : FormsPkg D G NW CompW algW PtY)

theorem Formalism.L2.Geo.FormsPkg.mulC_add_right {j : ℕ} {w w' : WeightFamilies.Wt D j} (F : P.Cusp j w) (G' G'' : P.Cusp j w') :
    P.mulC j w w' F (G' + G'') = P.mulC j w w' F G' + P.mulC j w w' F G'' := by sorry
