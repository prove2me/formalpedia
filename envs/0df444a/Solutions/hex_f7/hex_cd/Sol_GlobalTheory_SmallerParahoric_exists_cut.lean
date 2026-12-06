-- Prove2me | solution 1 for GlobalTheory.SmallerParahoric.exists_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:45:18.601648+00:00
-- url     : https://prove2.me/submissions/090bbf49-5471-4b07-8ae6-d28dbdf985b2

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLaws
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_0a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemSmallerParahoricLevelModFirstBlocks
import Theorems.hex_3e.hex_a5.Thm_GlobalTheory_LevelProduct_finE_cmp
import Theorems.hex_4d.hex_d6.Thm_GlobalTheory_LevelProduct_piece_mem_St
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_LevelProduct_redFn_piece
import Theorems.hex_cf.hex_f7.Thm_GlobalTheory_LevelProduct_redFn_piece_eq_one
import Theorems.hex_5c.hex_77.Thm_GlobalTheory_LevelProduct_resS_phi_neg
import Theorems.hex_c3.hex_37.Thm_GlobalTheory_LevelProduct_resS_phi_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SmallerParahoric
open GlobalTheory.LevelProduct
namespace GlobalTheory.SmallerParahoric
theorem _root_.solution {D : D7} (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (h : GA D V) (hS : Lev.finE V h ∈ St β)
    (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) :
    ∃ k : GA D V, Lev.finE V k ∈ St β ∧ ∀ PP : Pl D.host.E,
      (PP.under (𝓞 D.host.F) ∈ S → redFn β PP (Lev.finE V k) = redFn β PP (Lev.finE V h)) ∧
      (PP.under (𝓞 D.host.F) ∉ S → redFn β PP (Lev.finE V k) = 1) := by
  induction S using Finset.cons_induction_on with
  | empty =>
    refine ⟨1, ?_, fun PP => ⟨fun hh => absurd hh (Finset.notMem_empty _), fun _ => ?_⟩⟩
    · rw [MonoidHom.map_one]; exact Subgroup.one_mem _
    · rw [MonoidHom.map_one]; exact redFn_one PP
  | cons v S hv ih =>
    obtain ⟨k, hk, hr⟩ := ih
    have hc : Lev.finE V (cmp V v h) ∈ St β := by
      rw [finE_cmp]; exact piece_mem_St (phi_idem v) (phi_idem' v) hS
    have hpos : ∀ PP : Pl D.host.E, PP.under (𝓞 D.host.F) = v →
        redFn β PP (Lev.finE V (cmp V v h)) = redFn β PP (Lev.finE V h) := fun PP e => by
      rw [finE_cmp]; exact redFn_piece (phi_idem v) (phi_idem' v) hS PP (resS_phi_pos e)
    have hneg : ∀ PP : Pl D.host.E, ¬ PP.under (𝓞 D.host.F) = v →
        redFn β PP (Lev.finE V (cmp V v h)) = 1 := fun PP e => by
      rw [finE_cmp] at hc ⊢; exact redFn_piece_eq_one (phi_idem' v) hc PP (resS_phi_neg e)
    refine ⟨cmp V v h * k, ?_, fun PP => ?_⟩
    · rw [MonoidHom.map_mul]; exact Subgroup.mul_mem _ hc hk
    · rw [MonoidHom.map_mul, redFn_mul hc hk, Finset.mem_cons]
      by_cases e : PP.under (𝓞 D.host.F) = v
      · refine ⟨fun _ => ?_, fun hn => absurd (Or.inl e) hn⟩
        rw [hpos PP e, (hr PP).2 (e ▸ hv), mul_one]
      · rw [hneg PP e, one_mul]
        exact ⟨fun hh => (hr PP).1 (hh.resolve_left e), fun hh => (hr PP).2 fun h' => hh (Or.inr h')⟩
end GlobalTheory.SmallerParahoric
