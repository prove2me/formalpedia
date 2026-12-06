-- Prove2me | solution 1 for GlobalTheory.RowsOrb.Basic.lmap_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:44:25.572822+00:00
-- url     : https://prove2.me/submissions/d3b6b2c1-a051-4f74-a0a3-f4b307e9f911

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisBis
import Definitions.hex_3e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitLatticeUnimodularAndPrimitive
import Theorems.hex_0c.hex_92.Thm_GlobalTheory_RowsOrb_Basic_hT_span_left
import Theorems.hex_46.hex_14.Thm_GlobalTheory_RowsOrb_Basic_hT_span_right
import Theorems.hex_0f.hex_38.Thm_GlobalTheory_RowsOrb_Basic_mem_XO
import Theorems.hex_ef.hex_09.Thm_GlobalTheory_RowsOrb_Basic_mem_orth_iff
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_26.hex_b5.Thm_GlobalTheory_RowsOrb_mem_Lmap
import Theorems.hex_31.hex_d1.Thm_GlobalTheory_RowsOrb_zb_coe
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Basic
variable {D : D7} (X : HidaSetting D)
namespace GlobalTheory.RowsOrb.Basic
theorem _root_.solution (u : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hF : FixedHyp D Λ (lf D (X.Fu u))) (t : D.host.E) :
    t • zb X u ∈ Lmap X u Λ ↔ t ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
  rw [mem_Lmap, Submodule.coe_smul, zb_coe, Submodule.mem_one]
  have hXsp : Xsp (lf D (X.Fu u)) = Submodule.span D.host.E (Set.range X.eX) := by
    show (X.Fu u).X = _
    rw [FlagG.X, X.Fu_e]
  have hz : (lf D (X.Fu u)).fl.z = X.zu u := X.flagZVector u
  constructor
  · intro h
    obtain ⟨l, hl, x, hx, hsum⟩ := Submodule.mem_sup.1 h
    have hxX := (mem_XO X u x).1 hx
    have hzo : t • X.zu u ∈ orth (VS D) (Submodule.span D.host.E (Set.range X.eX)) := by
      rw [mem_orth_iff]
      intro y hy
      rw [map_smul]
      rw [hT_span_left X.eX (X.zu u) (fun a => (X.zu_orth u a).1) hy, smul_zero]
    have hxo : x ∈ orth (VS D) (Submodule.span D.host.E (Set.range X.eX)) := by
      rw [mem_orth_iff]
      intro y hy
      exact hT_span_left X.eX x (fun a => hT_span_right X.eX (X.eX a) (fun b => X.ee a b) hxX) hy
    have hl' : l = t • X.zu u - x := by rw [← hsum, add_sub_cancel_right]
    have hlo : l ∈ orth (VS D) (Submodule.span D.host.E (Set.range X.eX)) := by
      rw [hl']; exact Submodule.sub_mem _ hzo hxo
    have hmem : t • (lf D (X.Fu u)).fl.z ∈ Lsub Λ (lf D (X.Fu u)) := by
      rw [hz]
      unfold Lsub Lrep
      rw [hXsp]
      refine Submodule.mem_inf.2 ⟨?_, hzo⟩
      rw [← hsum]
      exact Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨hl, hlo⟩) hxX
    obtain ⟨o, ho⟩ := hF.2.2.2.2 t hmem
    exact ⟨o, ho⟩
  · rintro ⟨o, rfl⟩
    apply Submodule.mem_sup_left
    have hzΛ : X.zu u ∈ Λ := by
      have := hF.2.2.1.1
      rwa [hz] at this
    rw [algebraMap_smul]
    exact Λ.smul_mem o hzΛ
end GlobalTheory.RowsOrb.Basic
