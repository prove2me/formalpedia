-- Prove2me | solution 1 for GlobalTheory.DefFree.form_mul_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:18:46.868773+00:00
-- url     : https://prove2.me/submissions/bc556d48-441f-448c-8537-50c96b28b1e3

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_a5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplicityMapPrescribedValueDefinite
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_1e.Thm_Formalism_IndefR_Lev_finE_eq
import Theorems.hex_76.hex_b7.Thm_Formalism_IndefR_Lev_mem_levA
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ae.hex_5d.Thm_GlobalTheory_DefFree_AdelCls_mem_levA
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DefFree
section
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : LevDat D.host.E ℂ V.rank}
set_option maxHeartbeats 1000000 in
private theorem apply_rangeRestrict_mul_eq_of_mem_adForms_of_mem_levS {c : CoefA V} (hχ : ∀ x, levFn β (flag1L L) x = 1) {f : Formalism.IndefR.Bridge.Gf V → c.W}
    (hf : f ∈ Formalism.IndefR.Bridge.AdForms (Formalism.IndefR.Bridge.ratF V) c.coef.ρ (levEnv V β L).J (levEnv V β L).χ)
    (g : GA D V) {k : GA D V} (hk : k ∈ levS V β (flag1L L)) :
    f ((finHom V).rangeRestrict (g * k)) = f ((finHom V).rangeRestrict g) := by
  have hf' : ∀ (γ : GQ V) (x : Formalism.IndefR.Bridge.Gf V) (q : (levEnv V β L).J),
      f (Formalism.IndefR.Bridge.ratF V γ * x * q) = ((levEnv V β L).χ q : ℂ) • c.coef.ρ γ (f x) := hf
  have hk0 : k ∈ levA V (lev D.sp.cm V.gram β (flag1L L)) := hk
  have hk' : finE V k ∈ lev D.sp.cm V.gram β (flag1L L) := (Formalism.IndefR.Lev.mem_levA.1 hk0).2
  have hJ : (finHom V).rangeRestrict k ∈ (levEnv V β L).J := by
    show Formalism.UG.bc (swapAE D) (finHom V k) ∈ lev D.sp.cm V.gram β (flag1L L)
    rw [← finE_eq]
    exact hk'
  have e1 := hf' 1 ((finHom V).rangeRestrict g) ⟨_, hJ⟩
  have hc1 : (levEnv V β L).χ ⟨_, hJ⟩ = 1 := hχ (Formalism.UG.bc (swapAE D) (finHom V k))
  rw [map_one, one_mul, map_one, hc1, Units.val_one, one_smul] at e1
  rw [map_mul]
  exact e1
end
end GlobalTheory.DefFree
end
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefFree
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : LevDat D.host.E ℂ V.rank}
namespace GlobalTheory.DefFree
theorem _root_.solution {c : CoefA V} (hχ : ∀ x, levFn β (flag1L L) x = 1) {f : Formalism.IndefR.Bridge.Gf V → c.W}
    (hf : f ∈ Formalism.IndefR.Bridge.AdForms (Formalism.IndefR.Bridge.ratF V) c.coef.ρ (levEnv V β L).J (levEnv V β L).χ)
    (g : GA D V) {k : GA D V} (hk : k ∈ levS V β (flag1L L)) :
    f ((finHom V).rangeRestrict (g * k)) = f ((finHom V).rangeRestrict g) := by
  exact apply_rangeRestrict_mul_eq_of_mem_adForms_of_mem_levS hχ hf g hk
end GlobalTheory.DefFree
