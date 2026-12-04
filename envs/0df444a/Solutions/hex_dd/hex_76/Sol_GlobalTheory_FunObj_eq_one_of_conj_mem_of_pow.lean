-- Prove2me | solution 1 for GlobalTheory.FunObj.eq_one_of_conj_mem_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:09:12.99326+00:00
-- url     : https://prove2.me/submissions/bfea8960-f69c-4a5e-a12b-9c060d1165f3

import Mathlib
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfConjMemOfPow
import Theorems.hex_bc.hex_f3.Thm_GlobalTheory_FunObj_fix_of_pow_eq_one
import Theorems.hex_df.hex_3d.Thm_GlobalTheory_FunObj_cong_of_conj_mem
import Theorems.hex_63.hex_86.Thm_Formalism_L2_Col_Deco_Ok_ext_on
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1c.hex_c8.Thm_Formalism_UG_P_global_lattice_isLattice_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV Formalism.UG
open GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable [StarRing E] {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {Λ : Submodule (𝓞 E) (Fin n → E)} {𝔪 : Ideal (𝓞 E)}
namespace GlobalTheory.FunObj
theorem _root_.solution (hΛ : Submodule.IsLattice E Λ) (h𝔪 : 𝔪 ≠ ⊥) {g : GL (Fin n) 𝒜} {γ : GL (Fin n) E}
    (h : g⁻¹ * bc ιA γ * g ∈ congLev hc J Λ 𝔪) (w : HeightOneSpectrum (𝓞 E)) (hw : 𝔪 ≤ w.asIdeal) {m : ℕ}
    (hm : (m : 𝓞 E) ∉ w.asIdeal) (h1 : γ ^ m = 1) : γ = 1 := by
  have hL := P.global_lattice_isLattice_holds F E (Fin n) Λ (Module.Finite.iff_fg.2 hΛ.fg) hΛ.span_eq_top g
  let δ : Module.End E (Fin n → E) := Matrix.toLinAlgEquiv' γ.1
  have hδ : δ ^ m = 1 := by rw [← map_pow, ← Units.val_pow_eq_pow_val, h1, Units.val_one, map_one]
  have h2 := fix_of_pow_eq_one hL.fg w.isMaximal (δ := δ.restrictScalars (𝓞 E))
    (fun y hy => Submodule.smul_mono_left hw ((cong_of_conj_mem hΛ h𝔪 h).2 y hy)) hm (by
      refine LinearMap.ext fun y => ?_
      rw [Module.End.pow_apply, LinearMap.coe_restrictScalars, ← Module.End.pow_apply, hδ]
      rfl)
  have h3 : δ = 1 := LinearMap.ext_on hL.span_eq_top h2
  exact Units.ext (Matrix.toLinAlgEquiv'.injective (h3.trans (map_one _).symm))
end GlobalTheory.FunObj
