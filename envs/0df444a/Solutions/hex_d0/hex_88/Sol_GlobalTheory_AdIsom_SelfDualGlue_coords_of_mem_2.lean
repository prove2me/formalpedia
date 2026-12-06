-- Prove2me | solution 2 for GlobalTheory.AdIsom.SelfDualGlue.coords_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:46:11.966374+00:00
-- url     : https://prove2.me/submissions/ee915688-223e-44c6-a320-2ebb1d4587f8

import Mathlib
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatGlueLatIffDual
import Definitions.hex_17.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAdelicGlueVectorOfSelfDualPrimitive
import Theorems.hex_c4.hex_23.Thm_GlobalTheory_AdIsom_SelfDualGlue_vA_flat
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d4.hex_fb.Thm_GlobalTheory_AdIsom_flat_inj
import Theorems.hex_79.hex_f7.Thm_GlobalTheory_AdIsom_mem_hat_glueLat
import Theorems.hex_e9.hex_ec.Thm_GlobalTheory_AdIsom_vA_mem_hat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdIsom GlobalTheory.AdIsom.SelfDualGlue
variable {D : D7} {u : D.what₂.Word} {Y X : HSp D} {ι : X.V →ₗ[D.host.E] Y.V} {z : Y.V}
namespace GlobalTheory.AdIsom.SelfDualGlue
theorem _root_.solution (h : IsLine Y X ι z u) {L₀ : Lat X} {x₀ x : X.V} {a : D.host.E}
    (hm : ι x + a • z ∈ glueLat Y X ι z u L₀ x₀) :
    ∃ x₁ ∈ hat L₀, ∃ b ∈ OA D, vA X x = x₁ + b • vA X x₀ ∧ inc D a = b * inc D (Tu D u)⁻¹ := by
  have hv := vA_mem_hat Y hm
  rw [vA_flat, mem_hat_glueLat] at hv
  obtain ⟨x₁, hx₁, b, hb, e⟩ := hv
  obtain ⟨e1, e2⟩ := flat_inj h e
  exact ⟨x₁, hx₁, b, hb, e1, e2⟩
end GlobalTheory.AdIsom.SelfDualGlue
