-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.EnergyMS.diffProd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:47.65749+00:00
-- url     : https://prove2.me/submissions/d2ffdbb5-5e27-4c5f-a8e6-9c798e9e819f

import Mathlib
import Definitions.hex_ef.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMS
import Definitions.hex_2f.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMSLeaf
import Theorems.hex_bf.hex_4b.Thm_Formalism_L2_SG_Pf_Carrier_EnergyMS_dN_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S IsDedekindDomain Function
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyMS
open Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Carrier.EnergyMS
theorem _root_.solution : DiffProd := by
  intro D X
  have hne : differentIdeal ℤ (𝓞 X.B.I.F) ≠ ⊥ := by
    intro h
    have h2 := NumberField.absNorm_differentIdeal (K := X.B.I.F) (𝓞 X.B.I.F)
    rw [h, Ideal.absNorm_bot] at h2
    exact NumberField.discr_ne_zero X.B.I.F (Int.natAbs_eq_zero.mp h2.symm)
  have hfin := Ideal.finite_mulSupport hne
  have hdN : dN X = fun v => ((Nat.castRingHom ℝ : ℕ →* ℝ).comp
      (Ideal.absNorm : Ideal (𝓞 X.B.I.F) →*₀ ℕ).toMonoidHom) (v.maxPowDividing (differentIdeal ℤ (𝓞 X.B.I.F))) :=
    funext (fun v => dN_eq X v)
  refine ⟨?_, ?_⟩
  · rw [hdN]
    exact hfin.subset (Function.mulSupport_comp_subset (map_one _) _)
  · rw [hdN, ← MonoidHom.map_finprod _ hfin, Ideal.finprod_heightOneSpectrum_factorization hne]
    show ((Ideal.absNorm (differentIdeal ℤ (𝓞 X.B.I.F)) : ℕ) : ℝ) = _
    rw [NumberField.absNorm_differentIdeal (K := X.B.I.F) (𝓞 X.B.I.F), Nat.cast_natAbs, Int.cast_abs]
end Formalism.L2.SG.Pf.Carrier.EnergyMS
