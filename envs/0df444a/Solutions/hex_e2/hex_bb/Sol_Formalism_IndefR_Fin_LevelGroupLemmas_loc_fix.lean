-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.loc_fix
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:05:12.126603+00:00
-- url     : https://prove2.me/submissions/c7420fd8-a3e2-4a46-a1fc-8a8888a3f925

import Definitions.hex_23.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SbHalfHalfInd
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_d8.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AlgebraMapAEEqZero
import Theorems.hex_e6.hex_c4.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_algIdem
import Theorems.hex_c1.hex_d9.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_eps_absorb
import Theorems.hex_b0.hex_26.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_eps_orth
import Theorems.hex_2d.hex_58.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_finE_resG_mem_St
import Theorems.hex_40.hex_f9.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_fix_inert
import Theorems.hex_79.hex_78.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_fix_split
import Theorems.hex_cc.hex_72.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_gaExt
import Theorems.hex_59.hex_f3.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_isDetAt_detAt
import Theorems.hex_13.hex_0b.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_mt_resG_sub
import Theorems.hex_4b.hex_0e.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_placeIdem_sA
import Theorems.hex_80.hex_8b.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_resG_mem_GfC
import Theorems.hex_df.hex_92.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_sA_idem
import Theorems.hex_b4.hex_0b.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_suppAt_resG
import Theorems.hex_51.hex_b7.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_two_not_mem_of_inert
import Theorems.hex_f8.hex_c7.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_unrAtV_of_unrOff
import Theorems.hex_9d.hex_cd.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_unrOff_detAt
import Theorems.hex_93.hex_20.Thm_Formalism_IndefR_Fin_idem_at
import Theorems.hex_a3.hex_3f.Thm_Formalism_IndefR_Fin_placeIdem_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
namespace Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Res
variable {D : D7}
end Res
end Formalism.IndefR.Fin.LevelGroupLemmas
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000
theorem solution (hSL : SplitLin D) (hPM : PlaceModelAt D) (hSOI : SplitOrInert D) {ψ : AddChar (AF D.host.F) ℂ}
    {S T : HSp D} {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (hW : IsWeilDatumO ψ S T χS χT om) (hI : WeilFull.SphInertAtO ψ S T χS χT om) (hrk : S.rank ≠ T.rank)
    (hev : Even S.rank ∨ Even T.rank)
    {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hsS : IsSelfDualC S ΛS) (hsT : IsSelfDualC T ΛT) {βS : GL (Fin S.rank) (Lev.EAf D)} {βT : GL (Fin T.rank) (Lev.EAf D)}
    (hfS : Formalism.L2.DIV.IsFrame βS ΛS) (hfT : Formalism.L2.DIV.IsFrame βT ΛT) (hLP : LatPres ΛS ΛT βS βT)
    {P : Finset (Formalism.L2.DIV.Pl D.host.E)} {e : AE D} (he : IsIdemSum e P) (huS : UnrOff e χS) (huT : UnrOff e χT)
    {f₀ : WO S T → ℂ} (hf₀ : IsThetaFunO ψ S T f₀) (hlat : IsLatVac (heisO ψ S T) (latAll S T ΛS ΛT) f₀)
    (hn : ∃ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 ∧ nrm2 μ 𝓕 f₀ = 1)
    {g : GA D S} {h : GA D T} (hgf : g ∈ GfC S) (hhf : h ∈ GfC T) (hgS : Lev.finE S g ∈ Formalism.L2.DIV.St βS)
    (hhT : Lev.finE T h ∈ Formalism.L2.DIV.St βT)
    (hgP : ∀ i j, (e + cA D e) * (Formalism.L2.Theta.mt S g - 1) i j = 0)
    (hhP : ∀ i j, (e + cA D e) * (Formalism.L2.Theta.mt T h - 1) i j = 0) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    om (resG S (sA v 1) g, resG T (sA v 1) h) f₀ = f₀ := by
  have hε : IsIdempotentElem (sA v (1 : v.adicCompletion D.host.F)) := sA_idem v
  obtain ⟨⟨es, hes, hesum⟩, hc⟩ := he
  set s := algebraMap (AF D.host.F) (AE D) (sA v 1) with hsdef
  have hgv : Lev.finE S (resG S (sA v 1) g) ∈ Formalism.L2.DIV.St βS := finE_resG_mem_St (V := S) hε hgS
  have hhv : Lev.finE T (resG T (sA v 1) h) ∈ Formalism.L2.DIV.St βT := finE_resG_mem_St (V := T) hε hhT
  by_cases hunder : ∃ PP ∈ P, belowPl PP = v
  ·
    obtain ⟨PP, hPP, rfl⟩ := hunder
    have hab := eps_absorb hes hesum hc hPP
    have hg1 : resG S (sA (belowPl PP) 1) g = 1 := by
      apply gaExt
      rw [mtG_one]
      ext i j
      have := mt_resG_sub (V := S) hε g i j
      rw [← hab, mul_assoc, hgP i j, mul_zero] at this
      simpa [sub_eq_zero] using this
    have hh1 : resG T (sA (belowPl PP) 1) h = 1 := by
      apply gaExt
      rw [mtG_one]
      ext i j
      have := mt_resG_sub (V := T) hε h i j
      rw [← hab, mul_assoc, hhP i j, mul_zero] at this
      simpa [sub_eq_zero] using this
    rw [hg1, hh1, ← Prod.one_eq_mk, map_one, Module.End.one_apply]
  · push Not at hunder
    have horth := eps_orth hes hesum hunder
    rcases hSOI v _ (placeIdem_sA v) with ⟨PP, hPPv, hPPc⟩ | hin
    ·
      obtain ⟨e', he', ε', hε', hse'⟩ := idem_at PP hPPc v hPPv
      rw [placeIdem_eq hε'] at hse'
      have hsp : IsSplitIdem D e' := he'.1
      have hsum1 : IsIdemSum e' {PP} := ⟨⟨fun _ => e', by simpa using he', by simp⟩, hsp.2.1⟩
      have horth' : (e + cA D e) * e' = 0 := by
        have : e' = e' * (e' + cA D e') := by rw [mul_add, hsp.1, hsp.2.1, add_zero]
        rw [this, hse', mul_comm e', ← mul_assoc, horth, zero_mul]
      have hfac : splitFacO χS χT (detAt e' S (resG S (sA v 1) g)) (detAt e' T (resG T (sA v 1) h)) = 1 := by
        simp only [splitFacO, unrOff_detAt he' horth' S hgv huT, unrOff_detAt he' horth' T hhv huS, inv_one, mul_one]
      have hgvi : Lev.finE S (resG S (sA v 1) g)⁻¹ ∈ Formalism.L2.DIV.St βS := by
        rw [map_inv]; exact inv_mem hgv
      have hhvi : Lev.finE T (resG T (sA v 1) h)⁻¹ ∈ Formalism.L2.DIV.St βT := by
        rw [map_inv]; exact inv_mem hhv
      exact fix_split hSL hPM hW hsS hsT he' hf₀ hlat hn (suppAt_resG (V := S) hε g hse') (suppAt_resG (V := T) hε h hse')
        (isDetAt_detAt hsp.1 S _) (isDetAt_detAt hsp.1 T _) hfac
        (fun t _ => hLP _ _ (resG_mem_GfC (V := S) hε hgf) (resG_mem_GfC (V := T) hε hhf) hgv hhv t)
        (fun t _ => hLP _ _ (inv_mem (resG_mem_GfC (V := S) hε hgf)) (inv_mem (resG_mem_GfC (V := T) hε hhf)) hgvi hhvi t)
    ·
      have hsupp : ∀ (V : HSp D) (x : GA D V), WeilFull.SuppV (sA v 1) V (resG V (sA v 1) x) := by
        intro V x i j
        rw [mt_resG_sub (V := V) hε x i j, ← mul_assoc, algIdem hε]
      exact fix_inert hI hrk hev hsS hsT hfS hfT (placeIdem_sA v) (two_not_mem_of_inert hin) hin
        (unrAtV_of_unrOff horth huS) (unrAtV_of_unrOff horth huT) (hsupp S g) (hsupp T h) hgv hhv hf₀ hlat
