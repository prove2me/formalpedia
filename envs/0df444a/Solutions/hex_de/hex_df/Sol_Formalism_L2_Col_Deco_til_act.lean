-- Prove2me | solution 1 for Formalism.L2.Col.Deco.til_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:02:36.211148+00:00
-- url     : https://prove2.me/submissions/873e8ea2-d1d2-4ae1-b98e-65b16864784f

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_c6.hex_6f.Thm_Formalism_L2_Col_padM_mulVec_snoc
import Theorems.hex_53.hex_f4.Thm_Formalism_L2_Col_tilN_gmap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco
theorem _root_.solution (d : Deco E n ∅ SG) (g : Sp E n ≃ₗ[E] Sp E n) (h : GLG E n SG) (pi : 𝓞 E) :
    (d.act g h).til (ST := ST) pi = (d.til (ST := ST) pi).act (extE g) (extG h) := by
  have mg : ∀ (L : Submodule (𝓞 E) (Sp E (n + 1))) (v : Sp E (n + 1)),
      v ∈ gmap (extE g) L ↔ (extE g).symm v ∈ L := by
    intro L v
    simp only [gmap, Submodule.mem_map, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro hv
      exact ⟨(extE g).symm v, hv, by simp⟩
  have hloc : ∀ (Q : HeightOneSpectrum (𝓞 E)) (x : Sp E (n + 1)),
      x ∈ localization₂ Q.asIdeal (tilN (gmap g d.N)) ↔ (extE g).symm x ∈ localization₂ Q.asIdeal (tilN d.N) := by
    intro Q x
    rw [tilN_gmap, localization_gmap_eq_gmap_localization, mg]
  apply Deco.ext
  · exact tilN_gmap g d.N
  · funext P x
    change (open Classical in if x ∈ localization₂ P.1.asIdeal (tilN (gmap g d.N))
        then redP P.1 (hStd E (n + 1) (z0 E n (algebraMap (𝓞 E) E pi)) x) else 0) =
      (open Classical in if (extE g).symm x ∈ localization₂ P.1.asIdeal (tilN d.N)
        then redP P.1 (hStd E (n + 1) (z0 E n (algebraMap (𝓞 E) E pi)) ((extE g).symm x)) else 0)
    rw [hermStd_lastVector_apply, hermStd_lastVector_apply, extE_symm_last]
    by_cases hm : (extE g).symm x ∈ localization₂ P.1.asIdeal (tilN d.N)
    · rw [if_pos ((hloc P.1 x).mpr hm), if_pos hm]
    · rw [if_neg (fun h' => hm ((hloc P.1 x).mp h')), if_neg hm]
  · funext w x
    change (open Classical in if x ∈ localization₂ w.1.asIdeal (tilN (gmap g d.N))
        then Fin.snoc (α := fun _ => 𝓞 E ⧸ w.1.asIdeal) ((h w).1.mulVec (d.be w (g.symm (initL E n x))))
          (redP w.1 (x (Fin.last n) / algebraMap (𝓞 E) E pi)) else 0) =
      (padM (𝓞 E ⧸ w.1.asIdeal) n (h w).1).mulVec (open Classical in
        if (extE g).symm x ∈ localization₂ w.1.asIdeal (tilN d.N)
        then Fin.snoc (α := fun _ => 𝓞 E ⧸ w.1.asIdeal) (d.be w (initL E n ((extE g).symm x)))
          (redP w.1 ((extE g).symm x (Fin.last n) / algebraMap (𝓞 E) E pi)) else 0)
    by_cases hm : (extE g).symm x ∈ localization₂ w.1.asIdeal (tilN d.N)
    · rw [if_pos ((hloc w.1 x).mpr hm), if_pos hm, padM_mulVec_snoc, initL_extE_symm, extE_symm_last]
    · rw [if_neg (fun h' => hm ((hloc w.1 x).mp h')), if_neg hm, Matrix.mulVec_zero]
end Deco
end Formalism.L2.Col
