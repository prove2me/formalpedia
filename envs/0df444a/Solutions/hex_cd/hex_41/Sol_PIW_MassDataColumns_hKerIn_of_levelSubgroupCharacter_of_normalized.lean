-- Prove2me | solution 1 for PIW.MassDataColumns.hKerIn_of_levelSubgroupCharacter_of_normalized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:22:19.344276+00:00
-- url     : https://prove2.me/submissions/5088c995-ab2a-4117-9839-d8da8ee46618

import Definitions.hex_1d.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LevelComponentsSurjective
import Definitions.hex_c6.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LocRed
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_11.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocKMem
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_PrincipalCongruenceLeLevel
import Theorems.hex_cd.hex_12.Thm_PIW_MassDataColumns_kgv_conj
import Theorems.hex_d9.hex_f6.Thm_PIW_MassDataColumns_kgv_of_gOf
import Theorems.hex_08.hex_d4.Thm_PIW_MassDataColumns_mem_conjugate_level_of_local
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_92.hex_18.Thm_PIW_MassDataColumns_mem_stabT_of_comp
import Theorems.hex_df.hex_10.Thm_PI_MassDataKppVolLemmas_Bridge_mem_Kf_iff
import Theorems.hex_d5.hex_0c.Thm_PI_MassDataKppVolLemmas_LocIdxLift_Kg
import Theorems.hex_ce.hex_76.Thm_PI_MassDataKppVolLemmas_single_component_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (hL : X.LevelSubgroupNormalized)
    (u : D.what₂.Word) (p : TypX X) : HKerIn X hb u p := by
  intro x hx
  set y : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J :=
    ((x : Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X u)) : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J)
    with hy_def
  have hyK : y ∈ Kv X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) p.1 := x.2
  have hyg : y ∈ Kgv X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) (gOf p) p.1 := hx
  obtain ⟨h, hKf, h1, h2⟩ := PI.MassDataKppVolLemmas.single_component_surjective X.B.I p.1 y hyK
  have hH : h ∈ Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u) := by
    apply mem_stabT_of_comp X.B.I h
    intro v
    by_cases hv : v = p.1
    · subst hv; rw [h1]; exact (x : Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X u)).2
    · rw [h2 v hv]; exact one_mem _
  have ha : finHA X hb (X.xu u) ∈ Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) :=
    (PI.MassDataKppVolLemmas.Bridge_mem_Kf_iff X.B.I hb (X.xu u)).2 (X.xu_K u)
  have hK2u : h ∈ K2u X hb u := by
    apply mem_conjugate_level_of_local X hb hK hL u h hKf
    intro q
    by_cases hq : q = p
    · subst hq
      have hap : PI.MassDataKppVolLemmas.piV X.B.I q.1 (finHA X hb (X.xu u)) ∈
          Kv X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) q.1 := by
        have := ha
        rw [Kf, Subgroup.mem_iInf] at this
        exact this q.1
      have hmem : PI.MassDataKppVolLemmas.piV X.B.I q.1 ((finHA X hb (X.xu u))⁻¹ * h * finHA X hb (X.xu u)) ∈
          Kgv X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) X.B.g q.1 := by
        rw [map_mul, map_mul, map_inv, h1]
        exact kgv_of_gOf X q _ (kgv_conj X.B.I.cm.sig X.B.I.J _ q.1 (gOf q) _ _ hap hyg)
      have hg0 : X.B.g ≠ 0 := by
        rw [X.g_eq]; exact mul_ne_zero (D.host.g_prime 0).ne_zero (D.host.g_prime 1).ne_zero
      obtain ⟨k, hk, hkc⟩ := PI.MassDataKppVolLemmas.LocIdxLift_Kg X.B.I hb q.1 X.B.g hg0 _ hmem
      exact ⟨k, (hL.1 k hk).1, hkc⟩
    · refine ⟨1, hK.1, ?_⟩
      have hq1 : q.1 ≠ p.1 := fun e => hq (Subtype.ext e)
      rw [finHA_one, map_one, map_mul, map_mul, map_inv, h2 q.1 hq1, mul_one, inv_mul_cancel]
  rw [Subgroup.mem_subgroupOf]
  refine ⟨⟨h, hH⟩, ?_, ?_⟩
  · apply Subgroup.subset_closure
    exact hK2u
  · apply Subtype.ext
    exact h1
end PIW.MassDataColumns
