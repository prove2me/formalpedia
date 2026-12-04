-- Prove2me | solution 1 for Formalism.L2.Geo.tiedX_fl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:00:50.836891+00:00
-- url     : https://prove2.me/submissions/50acf760-1b8d-4f73-ac7d-1c7f8989eafe

import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
import Definitions.hex_d4.hex_53.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsB
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_d8.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlLBridge
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Theorems.hex_3e.hex_27.Thm_Formalism_L2_Geo_recN_dat
import Theorems.hex_5d.hex_2f.Thm_Formalism_L2_Geo_recJ_dat
import Theorems.hex_6a.hex_39.Thm_Formalism_L2_Geo_md_heq
import Theorems.hex_3c.hex_5b.Thm_Formalism_L2_Geo_shimXFl_congr
import Theorems.hex_74.hex_e5.Thm_Formalism_L2_Geo_toShimX_fl
import Theorems.hex_08.hex_a8.Thm_Formalism_L2_Geo_degMFl_heq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel
open Formalism Formalism.L2 Formalism.L2.Geo
variable (D : D7)
variable (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ))
variable (X0 : DivX D)
namespace Formalism.L2.Geo
theorem _root_.solution : TiedX (jC := jC) (ng := ng1) (divXFl D jC X0) (fun _ => Finset.univ.image D.host.g)
    (prime_of_mem_image D) () (fun p _ => Equiv.refl _) (fun w => shimUFl D jC w) (fun _ _ _ => Equiv.refl _) where
  shv :=
    { lev := rfl
      shv := fun w h => (shimXFl_congr D jC _ _ _ _ (recN_dat D w) (recJ_dat D w h)).trans
        (toShimX_fl D jC w h _).symm }
  pl :=
    { wt := fun _ _ _ => rfl
      jc := fun _ _ _ => rfl
      mp := fun _ _ _ _ _ => rfl
      md := fun w h p _ la => md_heq D p (jC p la) (recJ_lt D w.S).le w.j_le (recN_dat D w) (recJ_dat D w h)
      curveM := fun _ _ _ _ _ => HEq.rfl
      degM := fun w _ _ _ _ => degMFl_heq D (recN_dat D w)
      htMdl := fun _ _ _ _ _ => HEq.rfl
      htCurve := fun w h p _ c c' hc => by
        have e : c = c' := eq_of_heq hc
        subst e
        exact ⟨rfl, HEq.rfl⟩ }
  geo :=
    { yv := fun _ _ _ _ => rfl
      ybd := fun _ _ _ _ => HEq.rfl
      lw := fun _ _ _ _ _ => HEq.rfl }
  lev_κg := rfl
end Formalism.L2.Geo
