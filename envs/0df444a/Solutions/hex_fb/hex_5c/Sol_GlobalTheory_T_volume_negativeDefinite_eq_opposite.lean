-- Prove2me | solution 1 for GlobalTheory.T.volume_negativeDefinite_eq_opposite
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:58:19.371756+00:00
-- url     : https://prove2.me/submissions/39429425-a68b-4b7c-84c3-3819acf6c0a8

import Mathlib
import Definitions.hex_81.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeNegativeDefiniteEqOpposite
import Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NegGram
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeNegativeDefiniteEqOppositeStatement
import Theorems.hex_c9.hex_12.Thm_Formalism_BasicNotions_sig_sum
import Theorems.hex_21.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_KSub_eq
import Theorems.hex_54.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_isOpen_SFin
import Theorems.hex_7a.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_stab_finite
import Theorems.hex_d2.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_borelHA
import Theorems.hex_1c.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_countableGamma
import Theorems.hex_08.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measurableMulHA
import Theorems.hex_3d.hex_14.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measure_fd_toReal
import Theorems.hex_a0.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_measure_KSub
import Theorems.hex_b8.hex_32.Thm_GlobalTheory_NegSpace_neg_rank
import Theorems.hex_dc.hex_4b.Thm_GlobalTheory_NegSpace_neg_sig
import Theorems.hex_4a.hex_31.Thm_GlobalTheory_NegVol_transport
import Theorems.hex_26.hex_19.Thm_GlobalTheory_T_hermitianSpaceOppositeForm_signatureCondition
import Theorems.hex_53.hex_5d.Thm_GlobalTheory_T_lattice_stabilizer_doubleCosets_classRest_mass
import Theorems.hex_d8.hex_b1.Thm_GlobalTheory_T_negDefinite_selfDualStabilizer_volume_one
import Theorems.hex_8f.hex_23.Thm_GlobalTheory_T_unitaryGroup_neg_form_compatible
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.NegVol
theorem vol_neg_eq : ∀ D : D7, VolTie D → ∀ (W : HSpace D.host.E) (n : ℕ), W.SigOK → (∀ τ, W.sig τ = (0, n)) →
    D.vol W = D.vol (GlobalTheory.NegSpace.neg W) := by
  intro D hT W n hW hsig
  set W' := GlobalTheory.NegSpace.neg W with hW'def
  have hW' : W'.SigOK := GlobalTheory.T.hermitianSpaceOppositeForm_signatureCondition _ W hW
  have hn : n = W.rank := by
    have := Formalism.BasicNotions.sig_sum W hW D.host.φ₀
    rw [hsig] at this; simpa using this
  have hsig' : ∀ τ, W'.sig τ = (W'.rank, 0) := by
    intro τ
    rw [GlobalTheory.NegSpace.neg_sig, hsig τ, GlobalTheory.NegSpace.neg_rank, ← hn]

  obtain ⟨⟨μ, hμ⟩, hall⟩ := hT W 0 n hW hsig
  obtain ⟨⟨𝓕, h𝓕⟩, hF⟩ := hall μ hμ
  obtain ⟨⟨μ', hμ'⟩, hall'⟩ := hT W' W'.rank 0 hW' hsig'
  obtain ⟨⟨𝓕', h𝓕'⟩, hF'⟩ := hall' μ' hμ'

  obtain ⟨φ, -, hΓ, hS⟩ := GlobalTheory.T.unitaryGroup_neg_form_compatible D.host.F D.host.E D.sp.cm.sig W.rank W.gram (-W.gram) rfl

  obtain ⟨m, g', hcov', hdisj', -⟩ := GlobalTheory.T.lattice_stabilizer_doubleCosets_classRest_mass D W' hW' hsig'
  have hfin' : ∀ i, (Unfold.stab (GamA D W') (StabFin.SFin D.sp.cm.sig W'.gram (L0c D W')) (g' i)).Finite :=
    fun i => StabFin.stab_finite W' D.sp.cm.sig (fun _ => rfl) (fun τ => D.sp.cm.cmUnram.2.1 τ) hW' hsig' _
      (fun k hk y hy => (hk y).mp hy) (g' i)
  obtain ⟨hcov, hdisj, hfin, hcard⟩ := transport φ.toMulEquiv
    (Γ := GamA D W) (K := StabFin.SFin D.sp.cm.sig W.gram (L0c D W))
    (Γ' := (GamA D W' : Subgroup (HA (AF D.host.F) D.sp.cm.sig (-W.gram))))
    (K' := (StabFin.SFin D.sp.cm.sig W'.gram (L0c D W') : Subgroup (HA (AF D.host.F) D.sp.cm.sig (-W.gram)))) hΓ (hS _) g' hcov' hdisj' hfin'

  have hK1 : μ (StabFin.SFin D.sp.cm.sig W.gram (L0c D W) : Set _) = 1 := GlobalTheory.T.negDefinite_selfDualStabilizer_volume_one D W n hW hsig μ hμ
  obtain ⟨θ, hθ⟩ := hμ'.2.1
  obtain ⟨A, hA⟩ := (hμ'.2.2 θ hθ).1
  have hK1' : μ' (StabFin.SFin D.sp.cm.sig W'.gram (L0c D W') : Set _) = 1 := by
    have hK : KSub D W' W'.rank 0 θ A = StabFin.SFin D.sp.cm.sig W'.gram (L0c D W') :=
      SetLike.coe_injective (StabFin.KSub_eq D W' hW' hsig' θ hθ A hA)
    rw [← hK]; exact measure_KSub D W' W'.rank μ' hμ' θ hθ A hA
  have := Unfold.borelHA D.sp.cm.sig W.gram
  have := Unfold.borelHA D.sp.cm.sig W'.gram
  haveI := hμ.1
  haveI := hμ'.1
  haveI := Unfold.measurableMulHA D.sp.cm.sig W.gram
  haveI := Unfold.measurableMulHA D.sp.cm.sig W'.gram
  haveI : Countable (GamA D W) := Unfold.countableGamma D.sp.cm.sig W.gram
  haveI : Countable (GamA D W') := Unfold.countableGamma D.sp.cm.sig W'.gram
  have e := Unfold.measure_fd_toReal μ (StabFin.isOpen_SFin W D.sp.cm.sig).measurableSet hK1 _ hcov hdisj hfin h𝓕
  have e' := Unfold.measure_fd_toReal μ' (StabFin.isOpen_SFin W' D.sp.cm.sig).measurableSet hK1' g' hcov' hdisj'
    hfin' h𝓕'
  rw [hF 𝓕 h𝓕, ENNReal.toReal_ofReal (D.vol_pos W).le] at e
  rw [hF' 𝓕' h𝓕', ENNReal.toReal_ofReal (D.vol_pos W').le] at e'
  rw [e, e']
  exact Finset.sum_congr rfl fun i _ => congrArg (fun k : ℕ => ((k : ℝ))⁻¹) (hcard i)
end GlobalTheory.NegVol
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, VolTie D → ∀ (W : HSpace D.host.E) (n : ℕ), W.SigOK → (∀ τ, W.sig τ = (0, n)) → D.vol W = D.vol (GlobalTheory.NegSpace.neg W) := by
  first | exact @GlobalTheory.NegVol.vol_neg_eq | exact GlobalTheory.NegVol.vol_neg_eq | (intros; apply GlobalTheory.NegVol.vol_neg_eq <;> assumption)
