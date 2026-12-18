-- Prove2me | solution 1 for DynApproxIdx.Main.private_index_fragment_realization
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:51:50.676159+00:00
-- url     : https://prove2.me/submissions/d677aec3-e1ef-4a98-b59f-328a3c8382af
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_bf.hex_33.Def_DynApproxIdx_Main_AnchorMaintenance
import Theorems.hex_9e.hex_ea.Thm_DynApproxIdx_Main_anchor_catalog_edit
import Theorems.hex_56.hex_9b.Thm_DynApproxIdx_Main_native_private_anchor_drivers

open DynApproxIdx.Main DynApproxIdx.Main.PrivateServiceAssembly DynApproxIdx.Main.AnchorMaintenance

private theorem normal_sound {D : Table} {T U out : List ℕ} {o : Op} {post : Table → Prop}
    {k : ℕ} {time B : ℝ} {bad : Prop} (h : Normal D T U o post k out time B bad) :
    ∃ E, post E ∧ Evidence D E T U o k out time B bad := by
  cases o with
  | qry κ P =>
    obtain ⟨mem,eq,obs⟩ := h
    exact ⟨D,mem,rfl,eq,obs⟩
  | ins _ _ | del _ =>
    obtain ⟨R,X,base,rate,eq,edit,mem,cost⟩ := h
    subst U
    obtain ⟨patch,rep,canon,bound⟩ := anchor_catalog_edit edit
    let touched : ℝ := ((R.erase.card + R.add.card : ℕ) : ℝ)
    refine ⟨_,mem rep canon,R.erase,R.add,base + rate * R.limit - rate * touched,
      rate,rfl,patch,?_⟩
    intro good
    obtain ⟨pos,minimum,elapsed,cap⟩ := cost good
    have le : touched ≤ R.limit := Nat.cast_le.mpr bound
    refine ⟨sub_nonneg.mpr ?_,minimum,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_left le (by linarith : 0 ≤ rate)).trans
        (le_add_of_nonneg_left pos)
    · simpa only [touched,sub_add_cancel] using elapsed
    · simpa only [touched,sub_add_cancel] using cap

theorem solution : PrivateServiceAssembly.Construction := by
  intro build erase first del singleton reclaim resume oracle resources
  obtain ⟨c,hc,e,H⟩ := native_private_anchor_drivers build erase first del singleton reclaim
    resume oracle resources
  refine ⟨c,hc,e,?_⟩
  intro a ha
  obtain ⟨ed,qu,A,d,hA,plan⟩ := H a ha
  refine ⟨ed,qu,A,d,hA,?_⟩
  intro k hk s σ hs large w hw
  obtain ⟨fault,I,hf,init,steps⟩ := plan k hk s σ hs large w hw
  refine ⟨fault,I,hf,init,?_⟩
  intro η i o hi
  obtain ⟨space,drive⟩ := steps η i o hi
  refine ⟨space,?_⟩
  intro direct R pc x D pc' atCode args inv
  obtain ⟨u,v,hu,hv,input,res⟩ := drive direct R pc x D pc' atCode args inv
  rcases res with ⟨out,exitPc,output,normal⟩|⟨same,txt,bad⟩
  · obtain ⟨E,holds,ev⟩ := normal_sound normal
    exact ⟨u,v,E,hu,hv,input,holds,Or.inl ⟨out,exitPc,output,ev⟩⟩
  · exact ⟨u,v,D,hu,hv,input,same,Or.inr ⟨rfl,txt,bad⟩⟩
