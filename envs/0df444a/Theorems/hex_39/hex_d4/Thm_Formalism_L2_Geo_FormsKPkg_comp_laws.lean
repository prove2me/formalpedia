-- Prove2me | Theorems.hex_39.hex_d4.Thm_Formalism_L2_Geo_FormsKPkg_comp_laws
-- name    : Formalism.L2.Geo.FormsKPkg.comp_laws
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:17.755131+00:00
-- url     : https://prove2.me/theorems/39d46473-ad0e-5f9f-9828-11060856206f
-- title:
--   Forms KPkg: comp laws
-- statement:
--   The Forms KPkg construction uses the comp laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/FormsK.lean#L441-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/FormsK.lean#L441-L454

import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
import Definitions.hex_c1.hex_4e.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_FormData
import Definitions.hex_9e.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_FormsK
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
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
attribute [instance] FormsKPkg.grpHb FormsKPkg.act FormsKPkg.cmpKFin
open Formalism.L2.Geo.FormsKPkg
variable {F : ShimFam D G Lev} (P : FormsKPkg F)

theorem Formalism.L2.Geo.FormsKPkg.comp_laws (j : ℕ) :
    (∀ x : P.fs.cuspF j, ∑ c, P.prC j c x = x) ∧
    (∀ c d (x : P.fs.cuspF j), c ≠ d → P.prC j c (P.prC j d x) = 0) ∧
    (∀ la (y : P.fs.Pt j la) (x : P.fs.cuspF j),
      (P.toFormData j).sn la y (P.prC j (P.cmpPt j la y) x : P.fs.Forms j) = (P.toFormData j).sn la y x) ∧
    (∀ la (y : P.fs.Pt j la) c (x : P.fs.cuspF j), c ≠ P.cmpPt j la y →
      (P.toFormData j).sn la y (P.prC j c x : P.fs.Forms j) = 0) ∧
    (∀ v c d (f g : P.fs.cuspF j), c ≠ d →
      (P.toFormData j).ip v (P.prC j c f : P.fs.Forms j) (P.prC j d g : P.fs.Forms j) = 0) := by sorry
